-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.GenericPosition.Choice
public import SurfaceEmbedding.Paper.Core

@[expose] public section

/-!
# One new disk after a given list
-/

namespace SurfaceEmbedding.GenericPosition

open Set Topology Filter Metric Manifold MeasureTheory Decomposition Paper
open scoped ContDiff Manifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- The conditions for a new disk `D` that comes after the list `d`. -/
structure Added {ι : Type*} [LinearOrder ι] (d : ι → CoordDisk M) (D : CoordDisk M) : Prop where
  transverse : ∀ i, ∀ p ∈ (d i).circle ∩ D.circle, ∀ v : E 2,
    (d i).dρ p v = 0 → D.dρ p v = 0 → v = 0
  no_triple : ∀ i j, i < j → (d i).circle ∩ (d j).circle ∩ D.circle = ∅
  critical : ∀ i, {p ∈ D.circle ∩ (d i).closedDisk | ∃ v : E 2, v ≠ 0 ∧ D.dρ p v = 0 ∧
    (d i).dxL p v = 0}.Finite
  crossing : ∀ i j, i < j → ∀ p ∈ (d j).circle ∩ D.circle ∩ (d i).closedDisk,
    (d i).dxL p ((d j).Y p) ≠ 0 ∧ (d i).dxL p (D.Y p) ≠ 0
  tangency : {p ∈ D.circle | D.dρ p (D.Y p) = 0}.Finite
  fields : ∀ i, {p ∈ D.circle ∩ (d i).closedDisk | (d i).dxL p (D.Y p) = 0}.Finite

variable [IsManifold (𝓡 2) ∞ M]

section OneDisk

variable {T : Tri M} {r : Fin 3} {σ ρ : ℝ} {a : E 2} {h0 : 0 < σ} {h1 : σ < T.δ} {ha : ‖a‖ < T.δ}

lemma mem_source {p : M} (hp : p ∈ (T.disk r σ a h0 h1 ha).coord.source) : p ∈ T.φ.source :=
  ((Tri.mem_phaseChart_source (t := T) (r := r) (a := a) (ha := ha)).1 hp).1

/-- The differential of a phase in the chart in which the disk is round. -/
lemma dxL_eq_lin {p : M} (hp : p ∈ (T.disk r σ a h0 h1 ha).coord.source) (v : E 2) :
    ((T.disk r σ a h0 h1 ha).dxL p : E 2 →L[ℝ] ℝ) v =
      inner ℝ (a + lin (T.α r) T.L T.c (T.φ p)) (vel T.φ p v) := by
  refine (Tri.dxL_apply hp v).trans ?_
  have h6 : ∀ b, vel T.φ p v b = ∑ i, dB T.φ p b i * v i := lin_apply (mfderiv (𝓡 2) (𝓡 2) T.φ p) v
  rw [inner_eq, ← lin_apply_eq, ← lin_apply_eq, h6, h6]
  simp only [Tri.cov, pullC, Fin.sum_univ_two]
  ring

/-- If a coordinate of a given disk is constant along the field of the new disk, then the two differentials are
parallel. -/
lemma cr_eq_zero {d : CoordDisk M} {p : M} (hp : p ∈ (T.disk r σ a h0 h1 ha).coord.source)
    (hp' : p ∈ d.coord.source) (h : d.dxL p ((T.disk r σ a h0 h1 ha).Y p) = 0) :
    cr (gr d T.φ (T.φ p)) (a + lin (T.α r) T.L T.c (T.φ p)) = 0 := by
  have hs : p ∈ T.φ.source := mem_source hp
  have h2 := CoordDisk.dxL_Y (T.disk r σ a h0 h1 ha) hp
  have h3 := (dxL_eq_lin (h0 := h0) (h1 := h1) (ha := ha) hp ((T.disk r σ a h0 h1 ha).Y p)).symm.trans h2.1
  have h4 := (dxL_eq_gr T.φ_mem hs hp' ((T.disk r σ a h0 h1 ha).Y p)).symm.trans h
  have h5 := vel_ne_zero T.φ_mem hs h2.2
  set V : E 2 := vel T.φ p ((T.disk r σ a h0 h1 ha).Y p)
  set b := a + lin (T.α r) T.L T.c (T.φ p)
  set x := gr d T.φ (T.φ p)
  rw [inner_eq] at h3 h4
  by_contra hne
  rw [cr] at hne
  refine h5 (ext_two ?_ ?_)
  · refine (mul_eq_zero.1 (?_ : (x 0 * b 1 - x 1 * b 0) * V 0 = 0)).resolve_left hne
    linear_combination b 1 * h4 - x 1 * h3
  · refine (mul_eq_zero.1 (?_ : (x 0 * b 1 - x 1 * b 0) * V 1 = 0)).resolve_left hne
    linear_combination x 0 * h3 - b 0 * h4

variable [T2Space M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The parameters of the points of a circle in a compact set. -/
lemma isCompact_param (h0 : 0 < ρ) (h1 : ρ ≤ T.R + T.δ) {K : Set M} (hK : IsCompact K) :
    IsCompact (Icc (-Real.pi) Real.pi ∩ T.pt ρ ⁻¹' K) :=
  isCompact_Icc.inter_right (hK.isClosed.preimage (Tri.continuous_pt h0.le h1))

/-- A coordinate with nondegenerate critical points on a circle has finitely many of them in a closed disk. -/
lemma finite_critical_centre {d : CoordDisk M} (h0 : 0 < ρ) (h1 : ρ ≤ T.R + T.δ)
    (hC : ∀ s, cpt T.c ρ s ∈ dom d T.φ → inner ℝ (gr d T.φ (cpt T.c ρ s)) (cvel ρ s) = 0 →
      inner ℝ (fderiv ℝ (gr d T.φ) (cpt T.c ρ s) (cvel ρ s)) (cvel ρ s) -
        inner ℝ (gr d T.φ (cpt T.c ρ s)) (cpt T.c ρ s - T.c) ≠ 0) :
    {p ∈ T.circ ρ ∩ d.closedDisk | ∃ v : E 2, v ≠ 0 ∧
      inner ℝ (T.φ p - T.c) (vel T.φ p v) = 0 ∧ d.dxL p v = 0}.Finite := by
  have hdom : ∀ s ∈ Icc (-Real.pi) Real.pi ∩ T.pt ρ ⁻¹' d.closedDisk, cpt T.c ρ s ∈ dom d T.φ :=
    fun s hs => ⟨Tri.cpt_target h0.le h1, d.image_subset hs.2⟩
  refine ((finite_zeros (isCompact_param h0 h1 (isCompact_closedDisk d))
    (fun s hs => hasDerivAt_crit (differentiableAt_gr T.φ_mem (hdom s hs)))
    fun s hs => hC s (hdom s hs)).image (T.pt ρ)).subset ?_
  rintro p ⟨⟨hp, hp'⟩, v, hv0, hv, hx⟩
  obtain ⟨s, hs, rfl⟩ := Tri.exists_pt hp
  refine ⟨s, ⟨⟨hs, hp'⟩, ?_⟩, rfl⟩
  have ht := Tri.cpt_target (t := T) (s := s) h0.le h1
  have hsrc : T.pt ρ s ∈ T.φ.source := T.φ.map_target ht
  have h3 : T.φ (T.pt ρ s) = cpt T.c ρ s := T.φ.right_inv ht
  have h4 := (dxL_eq_gr T.φ_mem hsrc (d.image_subset hp') v).symm.trans hx
  have h5 := vel_ne_zero T.φ_mem hsrc hv0
  rw [h3] at hv h4
  obtain ⟨κ, hκ⟩ := eq_smul_cvel h0 hv
  rw [hκ] at h4 h5
  rw [inner_smul_right] at h4
  exact (mul_eq_zero.1 h4).resolve_left fun h => h5 (by rw [h, zero_smul])

/-- The coordinate of a given disk is constant along the field of the new disk at finitely many points. -/
lemma finite_fields {d : CoordDisk M} (hρ : 0 < ρ) (hρ' : ρ ≤ T.R + T.δ)
    (hD : (T.disk r σ a h0 h1 ha).circle = T.circ ρ)
    (hC : ∀ s, cpt T.c ρ s ∈ dom d T.φ →
        cr (gr d T.φ (cpt T.c ρ s)) (a + lin (T.α r) T.L T.c (cpt T.c ρ s)) = 0 →
        cr (fderiv ℝ (gr d T.φ) (cpt T.c ρ s) (cvel ρ s)) (a + lin (T.α r) T.L T.c (cpt T.c ρ s)) +
          cr (gr d T.φ (cpt T.c ρ s)) (T.L • cvel ρ s) ≠ 0) :
    {p ∈ (T.disk r σ a h0 h1 ha).circle ∩ d.closedDisk |
      d.dxL p ((T.disk r σ a h0 h1 ha).Y p) = 0}.Finite := by
  have hdom : ∀ s ∈ Icc (-Real.pi) Real.pi ∩ T.pt ρ ⁻¹' d.closedDisk, cpt T.c ρ s ∈ dom d T.φ :=
    fun s hs => ⟨Tri.cpt_target hρ.le hρ', d.image_subset hs.2⟩
  refine ((finite_zeros (isCompact_param hρ hρ' (isCompact_closedDisk d))
    (fun s hs => hasDerivAt_cr (s := s) (ξ := fun s => gr d T.φ (cpt T.c ρ s))
      (w := fun s => lin (T.α r) T.L T.c (cpt T.c ρ s))
      ((differentiableAt_gr T.φ_mem (hdom s hs)).hasFDerivAt.comp_hasDerivAt s hasDerivAt_cpt)
      (hasDerivAt_lin (T.α r) T.L) a)
    fun s hs => hC s (hdom s hs)).image (T.pt ρ)).subset ?_
  rintro p ⟨⟨hp, hp'⟩, hx⟩
  have hpD := (T.disk r σ a h0 h1 ha).image_subset (circle_subset_closedDisk _ hp)
  have h4 := cr_eq_zero hpD (d.image_subset hp') hx
  rw [hD] at hp
  obtain ⟨s, hs, rfl⟩ := Tri.exists_pt hp
  refine ⟨s, ⟨⟨hs, hp'⟩, ?_⟩, rfl⟩
  have h3 : T.φ (T.pt ρ s) = cpt T.c ρ s := T.φ.right_inv (Tri.cpt_target hρ.le hρ')
  rwa [h3] at h4

end OneDisk

section List

variable [T2Space M] {ι : Type} [LinearOrder ι] {d : ι → CoordDisk M}

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
lemma dρ_shell {d : CoordDisk M} {t : Tri M} (h1 : t.φ = d.round) (h2 : t.c = d.center) (p : M)
    (v : E 2) : d.dρ p v = 0 ↔ inner ℝ (t.φ p - t.c) (vel t.φ p v) = 0 := by
  rw [h1, h2]
  exact dρ_eq d p v

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
lemma circle_shell {d : CoordDisk M} {t : Tri M} (h1 : t.φ = d.round) (h2 : t.c = d.center) :
    d.circle = t.circ d.radius := by
  rw [Tri.circ, h1, h2]
  rfl

/-- The circles of a list in position cross at finitely many points. -/
lemma finite_crossing (hd : Position d) {i j : ι} (hij : i ≠ j) :
    ((d i).circle ∩ (d j).circle).Finite := by
  obtain ⟨t, h1, h2, h3⟩ := exists_shell (d i)
  obtain ⟨t', h1', h2', h3'⟩ := exists_shell (d j)
  have hreg : t.Reg (d i).radius t' (d j).radius :=
    reg_of_transverse (d i).radius_pos h3 h3' fun p hp v hv hv' => by
      rw [← circle_shell h1 h2, ← circle_shell h1' h2'] at hp
      exact hd.transverse i j hij p hp v ((dρ_shell h1 h2 p v).2 hv) ((dρ_shell h1' h2' p v).2 hv')
  rw [circle_shell h1 h2, circle_shell h1' h2']
  exact hreg.finite (d i).radius_pos h3 h3'

/-- The points that a new circle has to avoid: the crossings of two given circles, and the points where a given
coordinate is constant along the field of a later disk on its circle. -/
def avoid (d : ι → CoordDisk M) : Set M :=
  (⋃ q ∈ {q : ι × ι | q.1 ≠ q.2}, (d q.1).circle ∩ (d q.2).circle) ∪
    ⋃ q ∈ {q : ι × ι | q.1 < q.2}, {p ∈ (d q.2).circle ∩ (d q.1).closedDisk |
      (d q.1).dxL p ((d q.2).Y p) = 0}

lemma countable_avoid [Countable ι] (hd : Position d) (hF : FieldsFinite d) : (avoid d).Countable :=
  ((to_countable _).biUnion fun _ hq => (finite_crossing hd hq).countable).union
    ((to_countable _).biUnion fun q hq => (hF q.1 q.2 hq).countable)

/-- A new disk with a good centre and a good linear part satisfies all conditions. -/
theorem added_of_good {t : ι → Tri M} (ht1 : ∀ i, (t i).φ = (d i).round)
    (ht2 : ∀ i, (t i).c = (d i).center) (ht3 : ∀ i, (d i).radius ≤ (t i).R + (t i).δ) {T : Tri M}
    {r : Fin 3} {σ ρ : ℝ} {a : E 2} (h0 : 0 < σ) (h1 : σ < T.δ) (ha : ‖a‖ < T.δ) (hρ : 0 < ρ)
    (hρ' : T.R + σ = ρ) (hreg : ∀ i, (t i).Reg (d i).radius T ρ)
    (hB : ∀ p ∈ avoid d, ‖T.φ p - T.c‖ ≠ ρ)
    (hC : ∀ i s, cpt T.c ρ s ∈ dom (d i) T.φ →
      inner ℝ (gr (d i) T.φ (cpt T.c ρ s)) (cvel ρ s) = 0 →
      inner ℝ (fderiv ℝ (gr (d i) T.φ) (cpt T.c ρ s) (cvel ρ s)) (cvel ρ s) -
        inner ℝ (gr (d i) T.φ (cpt T.c ρ s)) (cpt T.c ρ s - T.c) ≠ 0)
    (hbad : a ∉ T.badLin T ρ (T.α r))
    (hcross : ∀ i, ∀ p ∈ ⋃ j, (d j).circle ∩ T.circ ρ, T.φ p ∈ dom (d i) T.φ →
      cr (gr (d i) T.φ (T.φ p)) (a + lin (T.α r) T.L T.c (T.φ p)) ≠ 0)
    (hdeg : ∀ i s, cpt T.c ρ s ∈ dom (d i) T.φ →
      cr (gr (d i) T.φ (cpt T.c ρ s)) (a + lin (T.α r) T.L T.c (cpt T.c ρ s)) = 0 →
      cr (fderiv ℝ (gr (d i) T.φ) (cpt T.c ρ s) (cvel ρ s)) (a + lin (T.α r) T.L T.c (cpt T.c ρ s)) +
        cr (gr (d i) T.φ (cpt T.c ρ s)) (T.L • cvel ρ s) ≠ 0) :
    Added d (T.disk r σ a h0 h1 ha) := by
  have hTρ : ρ ≤ T.R + T.δ := by linarith
  have hD : (T.disk r σ a h0 h1 ha).circle = T.circ ρ := by
    rw [← hρ']
    rfl
  have hDsrc : ∀ p ∈ T.circ ρ, p ∈ (T.disk r σ a h0 h1 ha).coord.source := fun p hp =>
    (T.disk r σ a h0 h1 ha).image_subset (circle_subset_closedDisk _ (hD ▸ hp))
  have hDρ : ∀ p (v : E 2), (T.disk r σ a h0 h1 ha).dρ p v = 0 ↔
      inner ℝ (T.φ p - T.c) (vel T.φ p v) = 0 := dρ_shell rfl rfl
  have hnotF : ∀ p ∈ T.circ ρ, p ∉ avoid d := fun p hp hpF =>
    hB p hpF ((Tri.mem_circ hTρ).1 hp).2
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i => finite_fields hρ hTρ hD (hdeg i)⟩
  · rintro i p ⟨hp, hp'⟩ v hv hv'
    rw [circle_shell (ht1 i) (ht2 i)] at hp
    rw [hD] at hp'
    exact (hreg i).eq_zero (v := v) (d i).radius_pos (ht3 i) hTρ hp hp'
      ((dρ_shell (ht1 i) (ht2 i) p v).1 hv) ((hDρ p v).1 hv')
  · intro i j hij
    rw [hD]
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro p ⟨hp, hp'⟩
    exact hnotF p hp' (Or.inl (mem_biUnion (x := (i, j)) hij.ne hp))
  · intro i
    rw [hD]
    refine (finite_critical_centre hρ hTρ (hC i)).subset ?_
    rintro p ⟨hp, v, hv0, hv, hx⟩
    exact ⟨hp, v, hv0, (hDρ p v).1 hv, hx⟩
  · intro i j hij
    rw [hD]
    rintro p ⟨⟨hj, hp⟩, hi⟩
    refine ⟨fun h => hnotF p hp (Or.inr (mem_biUnion (x := (i, j)) hij ⟨⟨hj, hi⟩, h⟩)), fun h => ?_⟩
    exact hcross i p (mem_iUnion.2 ⟨j, hj, hp⟩)
      (mem_dom (mem_source (hDsrc p hp)) ((d i).image_subset hi))
      (cr_eq_zero (hDsrc p hp) ((d i).image_subset hi) h)
  · rw [hD]
    refine (Tri.finite_critical_disk hρ hTρ hbad).subset ?_
    rintro p ⟨hp, hx⟩
    have h4 := CoordDisk.dxL_Y (T.disk r σ a h0 h1 ha) (hDsrc p hp)
    exact ⟨⟨hp, Tri.closedDisk_subset_big (circle_subset_closedDisk _ (hD ▸ hp))⟩, _, h4.2,
      (hDρ p _).1 hx, (Tri.dxL_apply (hDsrc p hp) _).symm.trans h4.1⟩

/-- A small change of the centre and of the linear part puts one new disk in general position after a given
finite list. -/
theorem exists_disk [Finite ι] (hd : Position d) (hF : FieldsFinite d)
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {c α : E 2}
    {L ρ : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L) (hα : L * ρ < ‖α‖) (hc : closedBall c ρ ⊆ φ.target) {ε : ℝ}
    (hε : 0 < ε) : ∃ (c' α' : E 2) (D : CoordDisk M), dist c' c < ε ∧ dist α' α < ε ∧
      IsPhaseDisk φ c' α' α L ρ D ∧ Added d D := by
  obtain ⟨δ, hδ, hδρ, hδε, hsub, hlt⟩ := exists_margin φ.open_target hρ hc hα hε
  have hbig : ∀ c', dist c' c < δ → closedBall c' (ρ + 2 * δ) ⊆ φ.target := fun c' hc' =>
    (closedBall_subset_closedBall' (by linarith)).trans hsub
  have hlt' : δ + L * (ρ + 2 * δ) < ‖α‖ := by
    refine lt_of_le_of_lt ?_ hlt
    gcongr
    linarith
  choose t ht1 ht2 ht3 using fun i => exists_shell (d i)
  obtain ⟨c', hc', hA, hB, hC⟩ := exists_centre d
    (mkTri hφ c α hL hδ hδρ (hbig c (by simpa using hδ)) hlt') t (r := fun i => (d i).radius)
    (fun i => ⟨(d i).radius_pos, ht3 i⟩) (countable_avoid hd hF) hρ hδ c
  obtain ⟨T, hT⟩ : ∃ T : Tri M, T = mkTri hφ c' α hL hδ hδρ (hbig c' hc') hlt' := ⟨_, rfl⟩
  have e1 : T.φ = φ := by rw [hT]; rfl
  have e2 : T.c = c' := by rw [hT]; rfl
  have e3 : T.R = ρ - δ / 2 := by rw [hT]; rfl
  have e4 : T.δ = δ := by rw [hT]; rfl
  have e5 : T.α 0 = α := by rw [hT]; rfl
  have e6 : T.L = L := by rw [hT]; rfl
  have hTρ : ρ ≤ T.R + T.δ := by
    rw [e3, e4]
    linarith
  have hreg : ∀ i, (t i).Reg (d i).radius T ρ := by
    intro i s hs
    have h := (Tri.mem_circ hTρ).1 hs
    rw [hT] at h ⊢
    exact hA i s h.1 h.2
  have hXc : (⋃ i, (d i).circle ∩ T.circ ρ).Countable := countable_iUnion fun i => by
    rw [circle_shell (ht1 i) (ht2 i)]
    exact ((hreg i).finite (d i).radius_pos (ht3 i) hTρ).countable
  obtain ⟨a, ha, hbad, hcross, hdeg⟩ := exists_linear_part d T hρ hTρ hXc (T.α 0) hδ
  have hadd := added_of_good (r := 0) ht1 ht2 ht3 (T := T) (half_pos hδ)
    (by rw [e4]; exact half_lt_self hδ) (by rwa [e4]) hρ (by rw [e3]; ring) hreg
    (by rw [e1, e2]; exact hB) (by rw [e1, e2]; exact hC) hbad hcross hdeg
  refine ⟨c', α + a, _, hc'.trans hδε, ?_, ⟨e1, e2, ?_, ?_, ?_⟩, hadd⟩
  · rw [dist_eq_norm, add_sub_cancel_left]
    exact ha.trans hδε
  · change T.R + δ / 2 = ρ
    rw [e3]
    ring
  · intro p hp
    rw [← e1]
    exact mem_source hp
  · intro p _
    rw [← e1, ← e2, ← e5, ← e6]
    rfl

end List

end SurfaceEmbedding.GenericPosition
