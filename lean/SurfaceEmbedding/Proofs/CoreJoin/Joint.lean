-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CoreJoin.Finish

@[expose] public section

/-!
# The joint list

The fixed list comes first, then a second list. The operators of the second list add up to the identity on
tensors that vanish where `ψ = 0`. The operators of the fixed list add up to the identity on tensors that
vanish where `ζ = 0`. In the second list the tensor `ψ h` is replaced by `(ψ + η ζ) h`, so that all
coefficients are positive. The sum `Y` of the additional terms is subtracted with the operators of the fixed
list. For small `η` all inequalities remain true. A change `T` of the metric is divided into `ζ T` for the
fixed list and `(1 - ζ) T` for the second list.
-/

namespace SurfaceEmbedding.CoreJoin

open Set Topology Manifold Filter Paper ClosedAssembly
open scoped Manifold ContDiff

universe u

section Tensors

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

lemma smulT_eq_zero {c : M → ℝ} (T : Ten M) {p : M} (h : c p = 0) : smulT c T p = 0 :=
  ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => by
    change c p * T p v w = 0
    rw [h, zero_mul]

lemma smulT_eq_zero_of_ten (c : M → ℝ) {T : Ten M} {p : M} (h : T p = 0) : smulT c T p = 0 :=
  ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => by
    have h1 : T p v w = 0 := congrArg (fun X : E 2 →L[ℝ] E 2 →L[ℝ] ℝ => X v w) h
    change c p * T p v w = 0
    rw [h1, mul_zero]

lemma smulT_symm (c : M → ℝ) {T : Ten M} (hT : ∀ p v w, T p v w = T p w v) (p : M)
    (v w : TangentSpace (𝓡 2) p) : smulT c T p v w = smulT c T p w v :=
  congrArg (c p * ·) (hT p v w)

lemma sum_add_smul {ι : Type*} (s : Finset ι) (A B : ι → Ten M) (η : ℝ) :
    ∑ i ∈ s, (A i + η • B i) = ∑ i ∈ s, A i + η • ∑ i ∈ s, B i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ten_ext_apply fun p v w => (by ring : (0 : ℝ) = 0 + η * 0)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih]
    exact ten_ext_apply fun p v w => by
      simp only [add_apply₂, smul_apply₂]
      ring

/-- The coefficient `1 - η ℓ(Y)` of a fixed disk. -/
lemma term_fixed (d : CoordDisk M) (b f : M → ℝ) (η : ℝ) :
    term d b (fun p => 1 - η * f p) = (d.sq fun p => b p ^ 2) + η • ((-1 : ℝ) • term d b f) :=
  ten_ext_apply fun p v w => by
    rw [← term_one]
    simp only [add_apply₂, smul_apply₂, term_apply]
    ring

/-- The coefficient `(ψ + η ζ) ℓ(h)` of a new disk. -/
lemma term_new (d : CoordDisk M) {b : M → ℝ} (h0 : ∀ p ∉ d.carrier, b p = 0)
    (lam : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (h : Ten M) (ψ ζ : M → ℝ) (η : ℝ) :
    term d b (fun p => (ψ p + η * ζ p) * ell d lam h p) =
      diskOp d b lam (smulT ψ h) + η • diskOp d b lam (smulT ζ h) := by
  rw [diskOp_smulT d lam h0, diskOp_smulT d lam h0]
  exact ten_ext_apply fun p v w => by
    simp only [add_apply₂, smul_apply₂, term_apply]
    ring

end Tensors

/-- A property of all indices of the joint list. -/
lemma lex_forall {ι κ : Type*} {q : ι ⊕ₗ κ → Prop} (h1 : ∀ i, q (toLex (Sum.inl i)))
    (h2 : ∀ j, q (toLex (Sum.inr j))) : ∀ x, q x := by
  rintro (i | j)
  · exact h1 i
  · exact h2 j

/-- The fixed list with the forms `μ`, a second list with the forms `lam'`, and the cutoff `ζ`. The new
disks lie in the open set `V`, which does not contain the centres. -/
structure Joint {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
    (g : Met M) (F n : M → E 4) (P : Set M) {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ]
    [LinearOrder κ] (d : ι → CoordDisk M) (b : ι → M → ℝ) (ψ : M → ℝ) (h : Ten M) (U O : Set M)
    (μ : ι → E 2 → Matrix (Fin 2) (Fin 2) ℝ) (d' : κ → CoordDisk M) (b' : κ → M → ℝ)
    (lam' : κ → E 2 → Matrix (Fin 2) (Fin 2) ℝ) (ζ : M → ℝ) (V : Set M) : Prop where
  core : IsCore g F n P d b ψ h U O
  position : Position (concat d d')
  smooth_b : ∀ j, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (b' j)
  pos_b : ∀ j, ∀ p ∈ (d' j).carrier, 0 < b' j p
  zero_b : ∀ j, ∀ p ∉ (d' j).carrier, b' j p = 0
  smooth_lam : ∀ i, ∃ O : Set (E 2), IsOpen O ∧ (d' i).coord '' (d' i).closedDisk ⊆ O ∧
    ∀ j k, ContDiffOn ℝ ∞ (fun x => lam' i x j k) O
  ell_pos : ∀ j, ∀ p ∈ (d' j).closedDisk, 0 < ell (d' j) (lam' j) h p
  hess : ∀ j, ∀ p ∈ (d' j).closedDisk, 0 < (d' j).hess (gam F + ∑ i, (d i).sq (fun q => b i q ^ 2) +
    ∑ l with l < j, diskOp (d' l) (b' l) (lam' l) (smulT ψ h)) p
  sum_new : ∀ T : Ten M, (∀ p v w, T p v w = T p w v) → (∀ p, ψ p = 0 → T p = 0) →
    ∑ j, diskOp (d' j) (b' j) (lam' j) T = T
  smooth_μ : ∀ i, ∃ O : Set (E 2), IsOpen O ∧ (d i).coord '' (d i).closedDisk ⊆ O ∧
    ∀ j k, ContDiffOn ℝ ∞ (fun x => μ i x j k) O
  sum_fixed : ∀ T : Ten M, (∀ p v w, T p v w = T p w v) → (∀ p, ζ p = 0 → T p = 0) →
    ∑ i, diskOp (d i) (b i) (μ i) T = T
  smooth_ζ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ζ
  nonneg_ζ : ∀ p, 0 ≤ ζ p
  one_ζ : ∀ p ∈ V, ψ p = 0 → ζ p = 1
  new_subset : ∀ j, (d' j).closedDisk ⊆ V
  disjoint_V : Disjoint P V

namespace Joint

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {g : Met M} {F n : M → E 4} {P : Set M} {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ]
  [LinearOrder κ] {d : ι → CoordDisk M} {b : ι → M → ℝ} {ψ : M → ℝ} {h : Ten M} {U O : Set M}
  {μ : ι → E 2 → Matrix (Fin 2) (Fin 2) ℝ} {d' : κ → CoordDisk M} {b' : κ → M → ℝ}
  {lam' : κ → E 2 → Matrix (Fin 2) (Fin 2) ℝ} {ζ : M → ℝ} {V : Set M}

/-- The sum of the additional terms of the second list. -/
noncomputable def extra (h : Ten M) (d' : κ → CoordDisk M) (b' : κ → M → ℝ)
    (lam' : κ → E 2 → Matrix (Fin 2) (Fin 2) ℝ) (ζ : M → ℝ) : Ten M :=
  ∑ j, diskOp (d' j) (b' j) (lam' j) (smulT ζ h)

/-- The bump functions of the joint list. -/
def bumps (b : ι → M → ℝ) (b' : κ → M → ℝ) (x : ι ⊕ₗ κ) : M → ℝ := Sum.elim b b' (ofLex x)

/-- The linear forms of the joint list, for a change of the metric. -/
noncomputable def forms (d : ι → CoordDisk M) (μ : ι → E 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (d' : κ → CoordDisk M) (lam' : κ → E 2 → Matrix (Fin 2) (Fin 2) ℝ) (ζ : M → ℝ) (x : ι ⊕ₗ κ) :
    E 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  Sum.elim (fun i => cut (d i) ζ (μ i)) (fun j => cut (d' j) (fun p => 1 - ζ p) (lam' j)) (ofLex x)

/-- The coefficients of the joint list. -/
noncomputable def coefs (d : ι → CoordDisk M) (μ : ι → E 2 → Matrix (Fin 2) (Fin 2) ℝ) (ψ : M → ℝ)
    (h : Ten M) (d' : κ → CoordDisk M) (b' : κ → M → ℝ)
    (lam' : κ → E 2 → Matrix (Fin 2) (Fin 2) ℝ) (ζ : M → ℝ) (η : ℝ) (x : ι ⊕ₗ κ) : M → ℝ :=
  Sum.elim (fun i p => 1 - η * ell (d i) (μ i) (extra h d' b' lam' ζ) p)
    (fun j p => (ψ p + η * ζ p) * ell (d' j) (lam' j) h p) (ofLex x)

section Partial

variable (g F b μ ψ h d' b' lam' ζ)

omit [IsManifold (𝓡 2) ∞ M] in
/-- The partial sum below a fixed disk. -/
lemma partial_fixed (d : ι → CoordDisk M) (η : ℝ) (i : ι) :
    gam F + ∑ x with x < (toLex (Sum.inl i) : ι ⊕ₗ κ), term (concat d d' x) (bumps b b' x)
        (coefs d μ ψ h d' b' lam' ζ η x) =
      gam F + ∑ j with j < i, (d j).sq (fun q => b j q ^ 2) +
        η • ∑ j with j < i, (-1 : ℝ) • diskOp (d j) (b j) (μ j) (extra h d' b' lam' ζ) := by
  rw [sum_lt_inl, ten_add_assoc, ← sum_add_smul]
  exact congrArg (gam F + ·) (Finset.sum_congr rfl fun j _ => term_fixed (d j) (b j) _ η)

variable {b'} in
omit [IsManifold (𝓡 2) ∞ M] in
/-- The partial sum below a new disk. -/
lemma partial_new (h0 : ∀ j, ∀ p ∉ (d' j).carrier, b' j p = 0) (d : ι → CoordDisk M) (η : ℝ)
    (j : κ) :
    gam F + ∑ x with x < (toLex (Sum.inr j) : ι ⊕ₗ κ), term (concat d d' x) (bumps b b' x)
        (coefs d μ ψ h d' b' lam' ζ η x) =
      gam F + ∑ i, (d i).sq (fun q => b i q ^ 2) +
        ∑ l with l < j, diskOp (d' l) (b' l) (lam' l) (smulT ψ h) +
        η • (∑ i, (-1 : ℝ) • diskOp (d i) (b i) (μ i) (extra h d' b' lam' ζ) +
          ∑ l with l < j, diskOp (d' l) (b' l) (lam' l) (smulT ζ h)) := by
  have h1 : ∑ i, term (d i) (b i) (fun p => 1 - η * ell (d i) (μ i) (extra h d' b' lam' ζ) p) =
      ∑ i, (d i).sq (fun q => b i q ^ 2) +
        η • ∑ i, (-1 : ℝ) • diskOp (d i) (b i) (μ i) (extra h d' b' lam' ζ) := by
    rw [← sum_add_smul]
    exact Finset.sum_congr rfl fun i _ => term_fixed (d i) (b i) _ η
  have h2 : ∑ l with l < j, term (d' l) (b' l) (fun p => (ψ p + η * ζ p) * ell (d' l) (lam' l) h p) =
      ∑ l with l < j, diskOp (d' l) (b' l) (lam' l) (smulT ψ h) +
        η • ∑ l with l < j, diskOp (d' l) (b' l) (lam' l) (smulT ζ h) := by
    rw [← sum_add_smul]
    exact Finset.sum_congr rfl fun l _ => term_new (d' l) (h0 l) (lam' l) h ψ ζ η
  rw [sum_lt_inr]
  refine (congrArg₂ (fun S T => gam F + (S + T)) h1 h2).trans ?_
  exact ten_ext_apply fun p v w => by
    simp only [add_apply₂, smul_apply₂]
    ring

end Partial

variable (hJ : Joint g F n P d b ψ h U O μ d' b' lam' ζ V)
include hJ

lemma smooth_extra [T2Space M] : IsSmoothSym (extra h d' b' lam' ζ) :=
  CoreAssembly.isSmoothSym_sum _ fun j => isSmoothSym_diskOp (d' j) (hJ.smooth_b j) (hJ.zero_b j)
    (hJ.smooth_lam j) (isSmoothSym_smulT hJ.core.smooth_h hJ.smooth_ζ)

lemma extra_eq_zero {p : M} (hp : ζ p = 0) : extra h d' b' lam' ζ p = 0 := by
  rw [extra, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ =>
    diskOp_apply_zero (d' j) (lam' j) (hJ.zero_b j) fun _ => smulT_eq_zero h hp

lemma smooth_neg_op [T2Space M] (i : ι) :
    IsSmoothSym ((-1 : ℝ) • diskOp (d i) (b i) (μ i) (extra h d' b' lam' ζ)) :=
  isSmoothSym_const_smul (isSmoothSym_diskOp (d i) (hJ.core.list.smooth_b i) (hJ.core.list.zero_b i)
    (hJ.smooth_μ i) hJ.smooth_extra) _

lemma smooth_sq [T2Space M] (i : ι) : IsSmoothSym ((d i).sq fun q => b i q ^ 2) := by
  rw [← term_one]
  exact isSmoothSym_term (d i) (hJ.core.list.smooth_b i) (hJ.core.list.zero_b i)
    fun _ _ => contMDiffAt_const

lemma smooth_new [T2Space M] {c : M → ℝ} (hc : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ c) (j : κ) :
    IsSmoothSym (diskOp (d' j) (b' j) (lam' j) (smulT c h)) :=
  isSmoothSym_diskOp (d' j) (hJ.smooth_b j) (hJ.zero_b j) (hJ.smooth_lam j)
    (isSmoothSym_smulT hJ.core.smooth_h hc)

/-- For small `η` the Hessians on the fixed disks are positive. -/
lemma eventually_hess_fixed [T2Space M] (hF : Smooth F) (i : ι) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ (d i).closedDisk, 0 < (d i).hess
      (gam F + ∑ x with x < (toLex (Sum.inl i) : ι ⊕ₗ κ), term (concat d d' x) (bumps b b' x)
        (coefs d μ ψ h d' b' lam' ζ η x)) p := by
  simp only [partial_fixed]
  exact eventually_hess (d i) ((isSmoothSym_gam hF).add
    (CoreAssembly.isSmoothSym_sum _ fun j => hJ.smooth_sq j))
    (CoreAssembly.isSmoothSym_sum _ fun j => hJ.smooth_neg_op j) (hJ.core.hess i)

/-- For small `η` the Hessians on the new disks are positive. -/
lemma eventually_hess_new [T2Space M] (hF : Smooth F) (j : κ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ (d' j).closedDisk, 0 < (d' j).hess
      (gam F + ∑ x with x < (toLex (Sum.inr j) : ι ⊕ₗ κ), term (concat d d' x) (bumps b b' x)
        (coefs d μ ψ h d' b' lam' ζ η x)) p := by
  filter_upwards [eventually_hess (d' j) (((isSmoothSym_gam hF).add
      (CoreAssembly.isSmoothSym_sum _ fun i => hJ.smooth_sq i)).add
      (CoreAssembly.isSmoothSym_sum _ fun l => hJ.smooth_new hJ.core.smooth_ψ l))
    ((CoreAssembly.isSmoothSym_sum _ fun i => hJ.smooth_neg_op i).add
      (CoreAssembly.isSmoothSym_sum _ fun l => hJ.smooth_new hJ.smooth_ζ l)) (hJ.hess j)] with η hη
  rw [partial_new (h0 := hJ.zero_b)]
  exact hη

/-- The metric is the sum of all terms of the joint list. -/
lemma metric_eq (η : ℝ) : (fun p => g.inner p : Ten M) = gam F + ∑ x, term (concat d d' x)
    (bumps b b' x) (coefs d μ ψ h d' b' lam' ζ η x) := by
  have h1 : ∑ i, term (d i) (b i) (fun p => 1 - η * ell (d i) (μ i) (extra h d' b' lam' ζ) p) =
      ∑ i, (d i).sq (fun q => b i q ^ 2) +
        η • ∑ i, (-1 : ℝ) • diskOp (d i) (b i) (μ i) (extra h d' b' lam' ζ) := by
    rw [← sum_add_smul]
    exact Finset.sum_congr rfl fun i _ => term_fixed (d i) (b i) _ η
  have h2 : ∑ j, term (d' j) (b' j) (fun p => (ψ p + η * ζ p) * ell (d' j) (lam' j) h p) =
      smulT ψ h + η • extra h d' b' lam' ζ := by
    rw [← hJ.sum_new (smulT ψ h) (smulT_symm ψ hJ.core.smooth_h.1) fun p hp => smulT_eq_zero h hp,
      extra, ← sum_add_smul]
    exact Finset.sum_congr rfl fun j _ => term_new (d' j) (hJ.zero_b j) (lam' j) h ψ ζ η
  have hY : ∀ p v w, extra h d' b' lam' ζ p v w = extra h d' b' lam' ζ p w v := fun p v w => by
    simp only [extra, Finset.sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (mul_comm _ _)
  have h3 : ∑ i, (-1 : ℝ) • diskOp (d i) (b i) (μ i) (extra h d' b' lam' ζ) =
      (-1 : ℝ) • extra h d' b' lam' ζ := by
    have h4 := sum_add_smul Finset.univ (fun _ : ι => (0 : Ten M))
      (fun i => diskOp (d i) (b i) (μ i) (extra h d' b' lam' ζ)) (-1)
    rw [hJ.sum_fixed _ hY fun p hp => hJ.extra_eq_zero hp, Finset.sum_const_zero] at h4
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h4.trans ?_)
    · exact ten_ext_apply fun p v w => (zero_add _).symm
    · exact ten_ext_apply fun p v w => zero_add _
  rw [sum_lex]
  refine Eq.trans ?_ (congrArg₂ (fun S T => gam F + (S + T)) h1 h2).symm
  rw [h3]
  refine ten_ext_apply fun p v w => ?_
  have h4 := congrArg (fun X : E 2 →L[ℝ] E 2 →L[ℝ] ℝ => X v w) (hJ.core.metric p)
  refine h4.trans ?_
  change (gam F + ∑ i, (d i).sq (fun q => b i q ^ 2)) p v w + smulT ψ h p v w = _
  simp only [add_apply₂, smul_apply₂]
  ring

/-- The operators of the joint list add up to the identity on tensors that vanish off `V`. -/
lemma sum_eq (T : Ten M) (hT : ∀ p v w, T p v w = T p w v) (h0 : ∀ p ∈ Vᶜ, T p = 0) :
    ∑ x, diskOp (concat d d' x) (bumps b b' x) (forms d μ d' lam' ζ x) T = T := by
  have h1 : ∑ i, diskOp (d i) (b i) (cut (d i) ζ (μ i)) T = smulT ζ T := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => diskOp_cut (d i) (μ i)
      (hJ.core.list.zero_b i) ζ T) ?_
    exact hJ.sum_fixed _ (smulT_symm ζ hT) fun p hp => smulT_eq_zero T hp
  have h2 : ∑ j, diskOp (d' j) (b' j) (cut (d' j) (fun p => 1 - ζ p) (lam' j)) T =
      smulT (fun p => 1 - ζ p) T := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => diskOp_cut (d' j) (lam' j) (hJ.zero_b j) _ T) ?_
    refine hJ.sum_new _ (smulT_symm _ hT) fun p hp => ?_
    by_cases hV : p ∈ V
    · exact smulT_eq_zero T (by rw [hJ.one_ζ p hV hp, sub_self])
    · exact smulT_eq_zero_of_ten _ (h0 p hV)
  rw [sum_lex]
  refine (congrArg₂ (HAdd.hAdd (α := Ten M) (β := Ten M) (γ := Ten M)) h1 h2).trans ?_
  exact ten_ext_apply fun p v w => by
    rw [add_apply₂, smulT_apply, smulT_apply]
    ring

/-- The boundary conditions of the fixed list are the conditions of the joint list, where no new disk
is. -/
lemma boundary {O' : Set M} (hO : O' ⊆ O) (hd : ∀ j, Disjoint (d' j).closedDisk O') :
    BoundaryOn F n (concat d d') O' := by
  have hno : ∀ j, ∀ p ∈ (d' j).circle, p ∉ O' := fun j p hp =>
    disjoint_left.1 (hd j) (CoreAssembly.circle_subset _ hp)
  have hB := hJ.core.boundary
  refine ⟨lex_forall (fun i p hp => hB.ne_zero i p ⟨hp.1, hO hp.2⟩)
      fun j p hp => (hno j p hp.1 hp.2).elim,
    lex_forall (fun i p hp => hB.ne_neg i p ⟨hp.1, hO hp.2⟩)
      fun j p hp => (hno j p hp.1 hp.2).elim,
    lex_forall (fun i => lex_forall (fun i' hi p hp => ?_)
      fun j _ p hp => (hno j p hp.1.2 hp.2).elim) fun j _ _ p hp => (hno j p hp.1.1 hp.2).elim,
    lex_forall (fun i => lex_forall (fun i' hi p hp => ?_)
      fun j _ p hp => (hno j p hp.1.2 hp.2).elim) fun j _ _ p hp => (hno j p hp.1.1 hp.2).elim⟩
  · exact hB.pos i i' (fun h1 => hi (by rw [h1])) p ⟨hp.1, hO hp.2⟩
  · exact hB.cross i i' (fun h1 => hi (by rw [h1])) p ⟨hp.1, hO hp.2⟩

/-- For small `η` the joint list has all properties for the last step. -/
theorem eventually_listData [T2Space M] (hF : Smooth F) {O' : Set M} (hO : O' ⊆ O)
    (hd : ∀ j, Disjoint (d' j).closedDisk O') : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ListData g F n P Vᶜ O' (concat d d') (bumps b b') (forms d μ d' lam' ζ)
        (coefs d μ ψ h d' b' lam' ζ η) := by
  have hell : ∀ i, ∀ p ∈ (d i).closedDisk, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (ell (d i) (μ i) (extra h d' b' lam' ζ)) p := fun i p hp => by
    obtain ⟨O₁, hO₁, hdO, hl⟩ := hJ.smooth_μ i
    exact contMDiffAt_ell (d i) hO₁ hdO hl hJ.smooth_extra hp
  have hell' : ∀ j, ∀ p ∈ (d' j).closedDisk, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (ell (d' j) (lam' j) h) p := fun j p hp => by
    obtain ⟨O₁, hO₁, hdO, hl⟩ := hJ.smooth_lam j
    exact contMDiffAt_ell (d' j) hO₁ hdO hl hJ.core.smooth_h hp
  filter_upwards [eventually_all.2 (hJ.eventually_hess_fixed hF),
    eventually_all.2 (hJ.eventually_hess_new hF),
    eventually_all.2 fun i => eventually_coef_pos (d i) fun p hp =>
      (hell i p hp).continuousAt.continuousWithinAt, self_mem_nhdsWithin] with η h1 h2 h3 h4
  have hη : 0 < η := h4
  exact
    { position := hJ.position
      disjoint := lex_forall hJ.core.disjoint fun j => hJ.disjoint_V.mono_right (hJ.new_subset j)
      smooth_b := lex_forall hJ.core.list.smooth_b hJ.smooth_b
      pos_b := lex_forall hJ.core.list.pos_b hJ.pos_b
      zero_b := lex_forall hJ.core.list.zero_b hJ.zero_b
      smooth_lam := lex_forall (fun i => smooth_cut (d i) (hJ.smooth_μ i) hJ.smooth_ζ)
        fun j => smooth_cut (d' j) (hJ.smooth_lam j) (contMDiff_const.sub hJ.smooth_ζ)
      smooth_c := lex_forall
        (fun i p hp => contMDiffAt_const.sub (contMDiffAt_const.mul (hell i p hp)))
        fun j p hp => ((hJ.core.smooth_ψ p).add (contMDiffAt_const.mul (hJ.smooth_ζ p))).mul
          (hell' j p hp)
      pos_c := lex_forall h3 fun j p hp => mul_pos (by
        have h5 := hJ.core.nonneg_ψ p
        have h6 := mul_nonneg hη.le (hJ.nonneg_ζ p)
        rcases h5.eq_or_lt with h7 | h7
        · rw [← h7, hJ.one_ζ p (hJ.new_subset j hp) h7.symm]
          linarith
        · linarith) (hJ.ell_pos j p hp)
      hess := lex_forall h1 h2
      metric := hJ.metric_eq η
      sum_eq := hJ.sum_eq
      boundary := hJ.boundary hO hd
      pairing := lex_forall (fun i p hp => hJ.core.pairing i p ⟨hp.1, hO hp.2⟩)
        fun j p hp => (disjoint_left.1 (hd j) (CoreAssembly.circle_subset _ hp.1) hp.2).elim }

end Joint

end SurfaceEmbedding.CoreJoin
