-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# A locally finite family of functions that separates points and directions

On every surface there is a sequence of smooth functions with compact supports, locally finite, that
together separate the points and the tangent directions. They are the coordinates of the maps `χ x`
and `χ`, for cutoffs `χ` in charts `x`.
-/

namespace SurfaceEmbedding.GenericOpen

open Set Topology Manifold Filter Function
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- A sequence of functions, given as coordinates of smooth maps into the plane, that is locally finite
with compact supports and separates points and directions. -/
structure SepFamily (h : ℕ → M → E 2) (a : ℕ → Fin 2) : Prop where
  smooth : ∀ j, Smooth (h j)
  hasCompactSupport : ∀ j, HasCompactSupport (h j)
  locallyFinite : LocallyFinite fun j => support (h j)
  point : ∀ p q, (∀ j, h j p (a j) = h j q (a j)) → p = q
  dir : ∀ p (v : TangentSpace (𝓡 2) p), (∀ j, dmap (h j) p v (a j) = 0) → v = 0

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

/-- The map that is cut off: a chart, or a constant with all coordinates one. -/
noncomputable def factor (c : M) : Bool → M → E 2
  | false => chartAt (E 2) c
  | true => fun _ => e 0 + e 1

omit [T2Space M] in
theorem contMDiffOn_factor (c : M) (b : Bool) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (factor c b) (chartAt (E 2) c).source := by
  cases b with
  | false => exact contMDiffOn_chart
  | true => exact contMDiffOn_const

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem factor_true_apply (c p : M) (i : Fin 2) : factor c true p i = 1 := by
  fin_cases i <;> simp [factor, e]

variable {ι : Type*}

/-- The cut off maps, indexed by the cutoffs, the two kinds of factors and the two coordinates. -/
noncomputable def cut (fs : SmoothBumpCovering ι (𝓡 2) M) (x : (ι × Bool) × Fin 2) (p : M) : E 2 :=
  fs x.1.1 p • factor (fs.c x.1.1) x.1.2 p

theorem smooth_cut (fs : SmoothBumpCovering ι (𝓡 2) M) (x : (ι × Bool) × Fin 2) :
    Smooth (cut fs x) :=
  (fs x.1.1).contMDiff_smul (contMDiffOn_factor _ _)

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem support_cut_subset (fs : SmoothBumpCovering ι (𝓡 2) M) (x : (ι × Bool) × Fin 2) :
    support (cut fs x) ⊆ support (fs x.1.1) := by
  intro p hp h0
  refine hp ?_
  change fs x.1.1 p • factor (fs.c x.1.1) x.1.2 p = 0
  rw [h0, zero_smul]

omit [IsManifold (𝓡 2) ∞ M] in
theorem hasCompactSupport_cut (fs : SmoothBumpCovering ι (𝓡 2) M) (x : (ι × Bool) × Fin 2) :
    HasCompactSupport (cut fs x) :=
  (fs x.1.1).hasCompactSupport.mono (support_cut_subset fs x)

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem locallyFinite_cut (fs : SmoothBumpCovering ι (𝓡 2) M) :
    LocallyFinite fun x => support (cut fs x) := by
  intro p
  obtain ⟨U, hU, hf⟩ := fs.locallyFinite p
  refine ⟨U, hU, ((hf.prod (finite_univ (α := Bool))).prod (finite_univ (α := Fin 2))).subset ?_⟩
  rintro x ⟨q, hq, hqU⟩
  exact ⟨⟨⟨q, support_cut_subset fs x hq, hqU⟩, mem_univ _⟩, mem_univ _⟩

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
/-- The cut off maps separate points. -/
theorem cut_point (fs : SmoothBumpCovering ι (𝓡 2) M) {p q : M}
    (h : ∀ x : (ι × Bool) × Fin 2, cut fs x p x.2 = cut fs x q x.2) : p = q := by
  set i := fs.ind p (mem_univ p) with hi
  have hp : fs i p = 1 := fs.apply_ind p (mem_univ p)
  have hq : fs i q = 1 := by
    have h1 : fs i p * factor (fs.c i) true p 0 = fs i q * factor (fs.c i) true q 0 :=
      h ((i, true), 0)
    rw [factor_true_apply, factor_true_apply, mul_one, mul_one, hp] at h1
    exact h1.symm
  refine (chartAt (E 2) (fs.c i)).injOn (fs.mem_chartAt_source_of_eq_one hp)
    (fs.mem_chartAt_source_of_eq_one hq) ?_
  ext a
  have h1 : fs i p * chartAt (E 2) (fs.c i) p a = fs i q * chartAt (E 2) (fs.c i) q a :=
    h ((i, false), a)
  rwa [hp, hq, one_mul, one_mul] at h1

omit [T2Space M] in
/-- The cut off maps separate directions. -/
theorem cut_dir (fs : SmoothBumpCovering ι (𝓡 2) M) {p : M} (v : TangentSpace (𝓡 2) p)
    (h : ∀ x : (ι × Bool) × Fin 2, dmap (cut fs x) p v x.2 = 0) : v = 0 := by
  set i := fs.ind p (mem_univ p) with hi
  have hp : p ∈ (chartAt (E 2) (fs.c i)).source := fs.mem_chartAt_ind_source p (mem_univ p)
  have h1 : ∀ a : Fin 2, cut fs ((i, false), a) =ᶠ[𝓝 p] chartAt (E 2) (fs.c i) := fun a => by
    filter_upwards [fs.eventuallyEq_one p (mem_univ p)] with q hq
    have h2 : fs i q = 1 := hq
    change fs i q • chartAt (E 2) (fs.c i) q = _
    rw [h2, one_smul]
  have h3 : mfderiv (𝓡 2) (𝓡 2) (chartAt (E 2) (fs.c i)) p v = 0 := by
    refine PiLp.ext fun a => ?_
    have h4 := h ((i, false), a)
    unfold dmap at h4
    rw [(h1 a).mfderiv_eq] at h4
    exact h4
  have h5 : (chartAt (E 2) (fs.c i)).MDifferentiable (𝓡 2) (𝓡 2) :=
    mdifferentiable_chart (fs.c i)
  exact h5.mfderiv_injective hp (h3.trans (map_zero _).symm)

/-- A countable family, numbered by the natural numbers. -/
theorem exists_sepFamily [SecondCountableTopology M] :
    ∃ (h : ℕ → M → E 2) (a : ℕ → Fin 2), SepFamily h a := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E 2) M
  obtain ⟨ι, fs, -⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 2) (M := M) isClosed_univ
    (U := fun _ => univ) fun _ _ => univ_mem
  have : Countable ι :=
    countable_univ_iff.mp (fs.locallyFinite.countable_univ fun i => (fs i).nonempty_support)
  obtain ⟨ν, hν⟩ := exists_injective_nat ((ι × Bool) × Fin 2)
  have h1 : ∀ x, extend ν (cut fs) 0 (ν x) = cut fs x := hν.extend_apply _ _
  have h2 : ∀ x, extend ν (fun x => x.2) (fun _ => (0 : Fin 2)) (ν x) = x.2 := hν.extend_apply _ _
  have h3 : ∀ j, (∃ x, ν x = j ∧ extend ν (cut fs) 0 j = cut fs x) ∨
      extend ν (cut fs) 0 j = fun _ => 0 := fun j => by
    by_cases hj : ∃ x, ν x = j
    · obtain ⟨x, rfl⟩ := hj
      exact Or.inl ⟨x, rfl, h1 x⟩
    · exact Or.inr (extend_apply' _ _ _ hj)
  refine ⟨extend ν (cut fs) 0, extend ν (fun x => x.2) fun _ => 0, fun j => ?_, fun j => ?_, ?_,
    fun p q hpq => cut_point fs fun x => ?_, fun p v hv => cut_dir fs v fun x => ?_⟩
  · rcases h3 j with ⟨x, -, hx⟩ | hj
    · rw [hx]; exact smooth_cut fs x
    · rw [hj]; exact contMDiff_const
  · rcases h3 j with ⟨x, -, hx⟩ | hj
    · rw [hx]; exact hasCompactSupport_cut fs x
    · rw [hj]; exact HasCompactSupport.zero
  · intro p
    obtain ⟨U, hU, hf⟩ := locallyFinite_cut fs p
    refine ⟨U, hU, (hf.image ν).subset ?_⟩
    rintro j ⟨q, hq, hqU⟩
    rcases h3 j with ⟨x, rfl, hx⟩ | hj
    · have hq' : extend ν (cut fs) 0 (ν x) q ≠ 0 := hq
      rw [hx] at hq'
      exact ⟨x, ⟨q, hq', hqU⟩, rfl⟩
    · exact absurd (congrFun hj q) hq
  · have := hpq (ν x)
    rwa [h1, h2] at this
  · have := hv (ν x)
    rwa [h1, h2] at this

end SurfaceEmbedding.GenericOpen
