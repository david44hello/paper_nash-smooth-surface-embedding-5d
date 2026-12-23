-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.GenericClosed
public import SurfaceEmbedding.Proofs.GenericOpen.Family

@[expose] public section

/-!
# Successive small changes with compact supports

A strictly short map is changed by `hⱼ cⱼ`, one function `hⱼ` of a separating family after the other.
The vector `cⱼ` is in general position and so small that the map stays strictly short. The sequence is
locally constant from some index on, and its limit is injective with an immersion in the first four
coordinates.
-/

namespace SurfaceEmbedding.GenericOpen

open Set Topology Manifold Filter Function GenericClosed
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {m n k : ℕ}

/-- The derivative of a map vanishes off the support. -/
theorem dmap_eq_zero {h : M → E n} {p : M} (hp : p ∉ tsupport h) (v : TangentSpace (𝓡 2) p) :
    dmap h p v = 0 := by
  have h0 : h =ᶠ[𝓝 p] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hp
  unfold dmap
  rw [h0.mfderiv_eq, mfderiv_const]
  rfl

omit [ChartedSpace (E 2) M] in
/-- A positive continuous function has a positive lower bound on a compact set. -/
theorem exists_pos_le_on {η : M → ℝ} (hc : Continuous η) (h0 : ∀ p, 0 < η p) {K : Set M}
    (hK : IsCompact K) : ∃ ε > 0, ∀ p ∈ K, ε ≤ η p := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun p hp => absurd hp (notMem_empty p)⟩
  · obtain ⟨p, -, hp⟩ := hK.exists_isMinOn hne hc.continuousOn
    exact ⟨η p, h0 p, fun q hq => hp hq⟩

section Step

variable [IsManifold (𝓡 2) ∞ M]

/-- For `h` with compact support, `f + hᵢ c` is strictly short and close to `f` for all small `c`. -/
theorem exists_short_add_compact (g : Met M) {f : M → E m} {h : M → E n} (hf : Short g f)
    (hh : Smooth h) (hK : HasCompactSupport h) (i : Fin n) {η : M → ℝ} (hη : Continuous η)
    (h0 : ∀ p, 0 < η p) :
    ∃ δ > 0, ∀ c : E m, ‖c‖ < δ → Short g (fun p => f p + h p i • c) ∧
      ∀ p, dist (f p + h p i • c) (f p) < η p := by
  have hS := (isSmoothSym_met g).sub (isSmoothSym_gam hf.1)
  have hpos := (short_iff.mp hf).2
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_bound_on_compact hS hpos (isSmoothSym_gam hf.1) hK
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_bound_on_compact hS hpos (isSmoothSym_gam hh) hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (ContMDiff.continuous hh).continuousOn
  obtain ⟨ε, hε, hεη⟩ := exists_pos_le_on hη h0 hK
  have hB0 : 0 < |B| + 1 := by positivity
  refine ⟨min 1 (min (1 / (C₁ + 2 * C₂)) (ε / (|B| + 1))), by positivity, fun c hc => ?_⟩
  obtain ⟨c1, hc⟩ := lt_min_iff.mp hc
  obtain ⟨c2, c3⟩ := lt_min_iff.mp hc
  rw [lt_div_iff₀ (by positivity)] at c2 c3
  refine ⟨⟨smooth_add_smul hf.1 hh i c, fun p v hv => ?_⟩, fun p => ?_⟩
  · rw [dmap_add_smul hf.1 hh]
    by_cases hp : p ∈ tsupport h
    · have h1 := (le_abs_self _).trans (hb₁ p hp v)
      have h2 := (le_abs_self _).trans (hb₂ p hp v)
      rw [gam_self] at h1 h2
      have h3 := inner_add_smul_lt (hpos p v hv) h1 ((sq_coord_le _ i).trans h2) c1.le c2
      refine h3.trans_eq ?_
      change _ + (g.inner p v v - inner ℝ (dmap f p v) (dmap f p v)) = _
      ring
    · have h1 : dmap h p v i = 0 := by rw [dmap_eq_zero hp]; rfl
      rw [h1, zero_smul, add_zero]
      exact hf.2 p v hv
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
    by_cases hp : p ∈ tsupport h
    · have h1 : ‖h p i‖ ≤ |B| :=
        (PiLp.norm_apply_le (h p) i).trans ((hB p hp).trans (le_abs_self B))
      have h2 := hεη p hp
      nlinarith [norm_nonneg c, mul_le_mul_of_nonneg_right h1 (norm_nonneg c)]
    · have h1 : h p i = 0 := by rw [image_eq_zero_of_notMem_tsupport hp]; rfl
      rw [h1, norm_zero, zero_mul]
      exact h0 p

/-- `f'` arises from `f` by a generic small change along the coordinate `i` of `h`. -/
structure Step (h : M → E n) (i : Fin n) (η : M → ℝ) (f f' : M → E (4 + k)) : Prop where
  eq_of_zero : ∀ p, h p = 0 → f' p = f p
  close : ∀ p, dist (f' p) (f p) < η p
  point : ∀ p q, f' p = f' q → h p i = h q i ∧ f p = f q
  dir : ∀ p (v : TangentSpace (𝓡 2) p), joinFst k (dmap f' p v) = 0 →
    dmap h p v i = 0 ∧ joinFst k (dmap f p v) = 0

theorem exists_step [SecondCountableTopology M] (g : Met M) (hk : 1 ≤ k) {f : M → E (4 + k)}
    {h : M → E n} (hf : Short g f) (hh : Smooth h) (hK : HasCompactSupport h) (i : Fin n)
    {η : M → ℝ} (hη : Continuous η) (h0 : ∀ p, 0 < η p) :
    ∃ f' : M → E (4 + k), Short g f' ∧ Step h i η f f' := by
  obtain ⟨δ, hδ, hs⟩ := exists_short_add_compact g hf hh hK i hη h0
  obtain ⟨c, hc, c1, c2⟩ := exists_generic_vector hk hf.1 hh i hδ
  obtain ⟨s1, s2⟩ := hs c hc
  refine ⟨fun p => f p + h p i • c, s1, fun p hp => ?_, s2, fun p q hpq => ?_, fun p v hv => ?_⟩
  · have h1 : h p i = 0 := by rw [hp]; rfl
    change f p + h p i • c = f p
    rw [h1, zero_smul, add_zero]
  · have h5 := c1 p q hpq
    have h7 : f p + h p i • c = f q + h q i • c := hpq
    rw [h5] at h7
    exact ⟨h5, add_right_cancel h7⟩
  · rw [dmap_add_smul hf.1 hh] at hv
    have h5 := c2 p v hv
    rw [h5, zero_smul, add_zero] at hv
    exact ⟨h5, hv⟩

end Step

section Sequence

/-- A sequence of successive choices. -/
theorem exists_sequence {X : Type*} {P : X → Prop} {R : ℕ → X → X → Prop}
    (hR : ∀ j x, P x → ∃ y, P y ∧ R j x y) {x₀ : X} (h0 : P x₀) :
    ∃ F : ℕ → X, F 0 = x₀ ∧ (∀ j, P (F j)) ∧ ∀ j, R j (F j) (F (j + 1)) := by
  have : Nonempty X := ⟨x₀⟩
  choose! next h1 h2 using hR
  let F : ℕ → X := fun j => Nat.rec x₀ (fun j x => next j x) j
  have hP : ∀ j, P (F j) := fun j => by
    induction j with
    | zero => exact h0
    | succ j ih => exact h1 j _ ih
  exact ⟨F, rfl, hP, fun j => h2 j _ (hP j)⟩

variable {h : ℕ → M → E n} {a : ℕ → Fin n} {F : ℕ → M → E (4 + k)}

/-- The total change after `j` steps. -/
theorem dist_le_of_steps {η : M → ℝ}
    (hF : ∀ j, Step (h j) (a j) (fun p => (1 / 2) ^ (j + 1) * η p) (F j) (F (j + 1)))
    (p : M) (j : ℕ) : dist (F j p) (F 0 p) ≤ (1 - (1 / 2) ^ j) * η p := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := dist_triangle (F (j + 1) p) (F j p) (F 0 p)
    have h2 := (hF j).close p
    have h3 : (1 - (1 / 2) ^ (j + 1)) * η p =
        (1 / 2) ^ (j + 1) * η p + (1 - (1 / 2) ^ j) * η p := by ring
    rw [h3]
    linarith

/-- A double point at a late step is a double point of all earlier functions. -/
theorem point_of_steps {η : ℕ → M → ℝ} (hF : ∀ j, Step (h j) (a j) (η j) (F j) (F (j + 1)))
    {p q : M} (N : ℕ) (hN : F N p = F N q) : ∀ j < N, h j p (a j) = h j q (a j) := by
  induction N with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ N ih =>
    obtain ⟨h1, h2⟩ := (hF N).point p q hN
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h3 | rfl
    · exact ih h2 j h3
    · exact h1

/-- A degenerate direction at a late step is one of all earlier functions. -/
theorem dir_of_steps {η : ℕ → M → ℝ} (hF : ∀ j, Step (h j) (a j) (η j) (F j) (F (j + 1))) {p : M}
    (v : TangentSpace (𝓡 2) p) (N : ℕ) (hN : joinFst k (dmap (F N) p v) = 0) :
    ∀ j < N, dmap (h j) p v (a j) = 0 := by
  induction N with
  | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
  | succ N ih =>
    obtain ⟨h1, h2⟩ := (hF N).dir p v hN
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h3 | rfl
    · exact ih h2 j h3
    · exact h1

/-- The sequence of the steps is locally constant from some index on. -/
theorem exists_limit {η : ℕ → M → ℝ} (hF : ∀ j, Step (h j) (a j) (η j) (F j) (F (j + 1)))
    (hl : LocallyFinite fun j => support (h j)) :
    ∃ f : M → E (4 + k), ∀ p, ∀ᶠ j in atTop, F j =ᶠ[𝓝 p] f := by
  refine LocallyFinite.exists_forall_eventually_atTop_eventuallyEq (hl.subset fun j p hp => ?_)
  exact fun h0 => hp ((hF j).eq_of_zero p h0)

end Sequence

end SurfaceEmbedding.GenericOpen
