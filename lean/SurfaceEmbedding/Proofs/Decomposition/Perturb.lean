-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Operator

@[expose] public section

/-!
# Small changes of the parameters of a system

The conditions of the decomposition lemma at the points of one disk are open in finitely many
parameters. So they stay true when all radii and linear parts are changed by small amounts, with a
bound for each member of the system.
-/

namespace SurfaceEmbedding.Decomposition.Sys

open Set Topology Filter Metric Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {ι : Type*} (S : Sys M ι)

/-- The solution `K` of `A K = H`, read in a chart. -/
noncomputable def solR (ψ : OpenPartialHomeomorph M (E 2)) (θ : ι → ℝ × E 2) (H : Ten M) (x : E 2) :
    Bil := Ring.inverse (S.opR ψ θ x) (rd H ψ x)

/-- The tensor `γ` with the partial sum over `s` for the tensor `H`, read in a chart. -/
noncomputable def partR (ψ : OpenPartialHomeomorph M (E 2)) (θ : ι → ℝ × E 2) (s : Finset ι)
    (γ H : Ten M) (x : E 2) : Bil :=
  rd γ ψ x + ∑ j ∈ s, S.termR ψ j (θ j) x (S.solR ψ θ H x)

/-- The conditions of the decomposition lemma at a point of the disk of a member, in the chart in which
this disk is round. -/
structure Good (B : ι → Finset ι) (γ h h' : Ten M) (θ : ι → ℝ × E 2) (i : ι) (x : E 2) : Prop where
  unit : IsUnit (S.opR (S.tri i).φ θ x)
  ell_pos : 0 < S.cfR (S.tri i).φ i x (S.solR (S.tri i).φ θ h x)
  det_pos : 0 < det2 (S.partR (S.tri i).φ θ (B i) γ h' x)
  hess_pos : 0 < hessF (phaseC ((S.tri i).α (S.dir i) + (θ i).2) (S.tri i).L (S.tri i).c x)
    (S.tri i).L (S.partR (S.tri i).φ θ (B i) γ h' x) (pdB (S.partR (S.tri i).φ θ (B i) γ h') x)

open Classical in
/-- Parameters that vanish outside a finite set. -/
noncomputable def ext (J : Finset ι) (ϑ : J → ℝ × E 2) (j : ι) : ℝ × E 2 :=
  if h : j ∈ J then ϑ ⟨j, h⟩ else 0

lemma ext_mem {J : Finset ι} (ϑ : J → ℝ × E 2) {j : ι} (h : j ∈ J) : ext J ϑ j = ϑ ⟨j, h⟩ :=
  dite_eq_left h

lemma ext_notMem {J : Finset ι} (ϑ : J → ℝ × E 2) {j : ι} (h : j ∉ J) : ext J ϑ j = 0 :=
  dite_eq_right h

lemma contDiff_ext (J : Finset ι) (j : ι) : ContDiff ℝ ∞ fun ϑ : J → ℝ × E 2 => ext J ϑ j := by
  by_cases h : j ∈ J
  · simp only [ext_mem _ h]
    exact contDiff_apply ℝ _ _
  · simp only [ext_notMem _ h]
    exact contDiff_const

lemma ext_zero (J : Finset ι) (j : ι) : ext J 0 j = 0 := by
  by_cases h : j ∈ J
  · rw [ext_mem _ h]
    rfl
  · exact ext_notMem _ h

variable {S}

lemma eventually_adm_ext (J : Finset ι) : ∀ᶠ ϑ in 𝓝 (0 : J → ℝ × E 2), S.Adm (ext J ϑ) := by
  have h1 : ∀ j : J, ∀ᶠ ϑ in 𝓝 (0 : J → ℝ × E 2),
      |(ϑ j).1| < (S.tri j).δ ∧ ‖(ϑ j).2‖ < (S.tri j).δ := by
    intro j
    have hδ := (S.tri j).δ_pos
    have h2 : ContinuousAt (fun ϑ : J → ℝ × E 2 => |(ϑ j).1|) 0 :=
      (continuous_abs.comp (continuous_fst.comp (continuous_apply j))).continuousAt
    have h3 : ContinuousAt (fun ϑ : J → ℝ × E 2 => ‖(ϑ j).2‖) 0 :=
      (continuous_norm.comp (continuous_snd.comp (continuous_apply j))).continuousAt
    exact (h2.eventually_lt continuousAt_const (by simpa using hδ)).and
      (h3.eventually_lt continuousAt_const (by simpa using hδ))
  filter_upwards [eventually_all.2 h1] with ϑ hϑ j
  by_cases h : j ∈ J
  · rw [ext_mem _ h]
    exact hϑ ⟨j, h⟩
  · rw [ext_notMem _ h]
    simpa using (S.tri j).δ_pos

section

variable [T2Space M]

/-- If a point is off the disks outside a finite set, so are the points near it. -/
lemma eventually_off {J : Finset ι} {p : M} (hJ : ∀ j ∉ J, p ∉ (S.tri j).big) :
    ∀ᶠ q in 𝓝 p, ∀ j ∉ J, q ∉ (S.tri j).big := by
  obtain ⟨J', hJ'⟩ := S.exists_finset_near p
  have h1 : ∀ j ∈ J', ∀ᶠ q in 𝓝 p, j ∉ J → q ∉ (S.tri j).big := by
    intro j _
    by_cases h : j ∈ J
    · exact Eventually.of_forall fun q hq => absurd h hq
    · filter_upwards [(S.tri j).isCompact_big.isClosed.isOpen_compl.mem_nhds (hJ j h)] with q hq _
        using hq
  filter_upwards [hJ', (Finset.eventually_all J').2 h1] with q hq hq' j hj
  by_cases h : j ∈ J'
  · exact hq' j h hj
  · exact hq j h

end

section Local

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] {ψ : OpenPartialHomeomorph M (E 2)}

lemma contDiffAt_termR_ext (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (J : Finset ι) (j : ι)
    {x : E 2} (hx : x ∈ ψ.target) :
    ContDiffAt ℝ ∞ (fun z : (J → ℝ × E 2) × E 2 => S.termR ψ j (ext J z.1 j) z.2) (0, x) := by
  have h1 : ContDiffAt ℝ ∞ (fun z : (J → ℝ × E 2) × E 2 => (ext J z.1 j, z.2)) (0, x) :=
    ((contDiff_ext J j).contDiffAt.comp (0, x) contDiffAt_fst).prodMk contDiffAt_snd
  refine ContDiffAt.comp (g := fun z : (ℝ × E 2) × E 2 => S.termR ψ j z.1 z.2) (0, x) ?_ h1
  refine contDiffAt_termR S hψ j ?_ hx
  rw [ext_zero]
  simpa using (S.tri j).δ_pos

lemma contDiffAt_opR_ext (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {J : Finset ι}
    {x : E 2} (hx : x ∈ ψ.target) (hJ : ∀ j ∉ J, ψ.symm x ∉ (S.tri j).big) :
    ContDiffAt ℝ ∞ (fun z : (J → ℝ × E 2) × E 2 => S.opR ψ (ext J z.1) z.2) (0, x) := by
  have h1 : ContDiffAt ℝ ∞ (fun z : (J → ℝ × E 2) × E 2 =>
      asymL + ∑ j ∈ J, S.termR ψ j (ext J z.1 j) z.2) (0, x) :=
    contDiffAt_const.add (ContDiffAt.sum fun j _ => contDiffAt_termR_ext hψ J j hx)
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ z : (J → ℝ × E 2) × E 2 in 𝓝 (0, x), S.Adm (ext J z.1) :=
    (continuousAt_fst (p := ((0 : J → ℝ × E 2), x))).eventually (eventually_adm_ext J)
  have hc : ContinuousAt (fun z : (J → ℝ × E 2) × E 2 => ψ.symm z.2) (0, x) :=
    ContinuousAt.comp (f := Prod.snd) (g := ψ.symm) (ψ.continuousAt_symm hx) continuousAt_snd
  filter_upwards [h2, hc.eventually (eventually_off hJ)] with z hz hz' using opR_eq_sum hz hz'

lemma contDiffAt_solR_ext (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {J : Finset ι}
    {x : E 2} (hx : x ∈ ψ.target) (hJ : ∀ j ∉ J, ψ.symm x ∉ (S.tri j).big)
    (hu : IsUnit (S.opR ψ (ext J 0) x)) {H : Ten M} (hH : IsSmoothSym H) :
    ContDiffAt ℝ ∞ (fun z : (J → ℝ × E 2) × E 2 => S.solR ψ (ext J z.1) H z.2) (0, x) := by
  obtain ⟨u, hu⟩ := hu
  have h1 : ContDiffAt ℝ ∞ Ring.inverse (S.opR ψ (ext J 0) x) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have h2 := ContDiffAt.comp (g := Ring.inverse)
    (f := fun z : (J → ℝ × E 2) × E 2 => S.opR ψ (ext J z.1) z.2) (0, x) h1
    (contDiffAt_opR_ext hψ hx hJ)
  have h3 : ContDiffAt ℝ ∞ (fun z : (J → ℝ × E 2) × E 2 => rd H ψ z.2) (0, x) :=
    ContDiffAt.comp (g := rd H ψ) (0, x) (contDiffAt_rd hH hψ hx) contDiffAt_snd
  exact h2.clm_apply h3

lemma contDiffAt_partR_ext (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {J : Finset ι}
    {x : E 2} (hx : x ∈ ψ.target) (hJ : ∀ j ∉ J, ψ.symm x ∉ (S.tri j).big)
    (hu : IsUnit (S.opR ψ (ext J 0) x)) {γ H : Ten M} (hγ : IsSmoothSym γ) (hH : IsSmoothSym H)
    (s : Finset ι) :
    ContDiffAt ℝ ∞ (fun z : (J → ℝ × E 2) × E 2 => S.partR ψ (ext J z.1) s γ H z.2) (0, x) := by
  have h3 : ContDiffAt ℝ ∞ (fun z : (J → ℝ × E 2) × E 2 => rd γ ψ z.2) (0, x) :=
    ContDiffAt.comp (g := rd γ ψ) (0, x) (contDiffAt_rd hγ hψ hx) contDiffAt_snd
  exact h3.add (ContDiffAt.sum fun j _ => (contDiffAt_termR_ext hψ J j hx).clm_apply
    (contDiffAt_solR_ext hψ hx hJ hu hH))

/-- The first derivatives in the point of a family of forms are continuous in all variables. -/
lemma continuousAt_pdB {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P → E 2 → Bil}
    {q : P} {x : E 2} (hF : ContDiffAt ℝ ∞ (fun z : P × E 2 => F z.1 z.2) (q, x)) :
    ContinuousAt (fun z : P × E 2 => pdB (F z.1) z.2) (q, x) := by
  have h1 : ContDiffAt ℝ ∞ (Function.uncurry fun z : P × E 2 => F z.1) ((q, x), x) :=
    ContDiffAt.comp (g := fun z : P × E 2 => F z.1 z.2) ((q, x), x) hF
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have h2 := ContDiffAt.fderiv (m := ∞) (x₀ := (q, x)) (g := Prod.snd) h1 contDiffAt_snd (by simp)
  exact continuousAt_pi.2 fun k => (h2.clm_apply contDiffAt_const).continuousAt

/-- At one point the conditions are open in the parameters and the point. -/
lemma eventually_good {B : ι → Finset ι} {γ h h' : Ten M} (hγ : IsSmoothSym γ) (hh : IsSmoothSym h)
    (hh' : IsSmoothSym h') {i : ι} {J : Finset ι} {x : E 2}
    (hx : x ∈ closedBall (S.tri i).c ((S.tri i).R + (S.tri i).δ))
    (hJ : ∀ j ∉ J, (S.tri i).φ.symm x ∉ (S.tri j).big) (h0 : S.Good B γ h h' (ext J 0) i x) :
    ∀ᶠ z in 𝓝 ((0 : J → ℝ × E 2), x), S.Good B γ h h' (ext J z.1) i z.2 := by
  set ψ := (S.tri i).φ with hψ'
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := (S.tri i).φ_mem
  have hxt : x ∈ ψ.target := (S.tri i).closedBall_subset_target hx
  have hbig : ψ.symm x ∈ (S.tri i).big := ⟨x, hx, rfl⟩
  have c1 := (contDiffAt_opR_ext hψ hxt hJ).continuousAt
  have c2 := contDiffAt_solR_ext hψ hxt hJ h0.unit hh
  have c3 := contDiffAt_partR_ext hψ hxt hJ h0.unit hγ hh' (B i)
  have c4 : ContDiffAt ℝ ∞ (fun z : (J → ℝ × E 2) × E 2 => S.cfR ψ i z.2) (0, x) :=
    ContDiffAt.comp (g := S.cfR ψ i) (0, x) (contDiffAt_cfR hψ hxt hbig) contDiffAt_snd
  have c5 : ContinuousAt (fun z : (J → ℝ × E 2) × E 2 =>
      phaseC ((S.tri i).α (S.dir i) + (ext J z.1 i).2) (S.tri i).L (S.tri i).c z.2) (0, x) := by
    refine continuousAt_pi.2 fun a => ?_
    have h1 : ContinuousAt (fun z : (J → ℝ × E 2) × E 2 => ext J z.1 i) (0, x) :=
      ((contDiff_ext J i).continuous.comp continuous_fst).continuousAt
    have h2 : ContinuousAt (fun z : (J → ℝ × E 2) × E 2 => (ext J z.1 i).2 a) (0, x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.continuousAt.comp (continuousAt_snd.comp h1)
    have h3 : ContinuousAt (fun z : (J → ℝ × E 2) × E 2 => z.2 a) (0, x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.continuousAt.comp continuousAt_snd
    exact (continuousAt_const.add h2).add (continuousAt_const.mul (h3.sub continuousAt_const))
  have c6 := continuousAt_hessF (q := (S.tri i).L) c5 c3.continuousAt (continuousAt_pdB
    (F := fun ϑ => S.partR ψ (ext J ϑ) (B i) γ h') c3)
    h0.det_pos.ne'
  have c7 : ContinuousAt (fun z : (J → ℝ × E 2) × E 2 =>
      det2 (S.partR ψ (ext J z.1) (B i) γ h' z.2)) (0, x) := by
    have h1 := fun a b => (contDiffAt_bil.1 c3 a b).continuousAt
    exact ((h1 0 0).mul (h1 1 1)).sub ((h1 0 1).mul (h1 1 0))
  filter_upwards [c1.eventually (Units.isOpen.mem_nhds h0.unit),
    continuousAt_const.eventually_lt (c4.clm_apply c2).continuousAt h0.ell_pos,
    continuousAt_const.eventually_lt c7 h0.det_pos,
    continuousAt_const.eventually_lt c6 h0.hess_pos] with z h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩

omit [IsManifold (𝓡 2) ∞ M] in
/-- The conditions on one disk depend on finitely many parameters only. -/
lemma good_congr {B : ι → Finset ι} {γ h h' : Ten M} {i : ι} {J : Finset ι} (hi : i ∈ J) {x : E 2}
    (hx : x ∈ (S.tri i).φ.target) (hJ : ∀ j ∉ J, (S.tri i).φ.symm x ∉ (S.tri j).big)
    {θ θ' : ι → ℝ × E 2} (hθ : S.Adm θ) (hθ' : S.Adm θ') (heq : ∀ j ∈ J, θ j = θ' j)
    (hg : S.Good B γ h h' θ i x) : S.Good B γ h h' θ' i x := by
  set ψ := (S.tri i).φ
  have h1 : ∀ᶠ y in 𝓝 x, ∀ j ∉ J, ψ.symm y ∉ (S.tri j).big :=
    (ψ.continuousAt_symm hx).eventually (eventually_off hJ)
  have h2 : ∀ᶠ y in 𝓝 x, S.opR ψ θ y = S.opR ψ θ' y := by
    filter_upwards [h1] with y hy
    rw [opR_eq_sum hθ hy, opR_eq_sum hθ' hy]
    exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [heq j hj])
  have h3 : S.partR ψ θ (B i) γ h' =ᶠ[𝓝 x] S.partR ψ θ' (B i) γ h' := by
    filter_upwards [h1, h2] with y hy hy'
    unfold partR solR
    rw [hy']
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    by_cases hj : j ∈ J
    · rw [heq j hj]
    · rw [termR_eq_zero (hθ j).1 (hy j hj), termR_eq_zero (hθ' j).1 (hy j hj)]
  have h4 : pdB (S.partR ψ θ (B i) γ h') x = pdB (S.partR ψ θ' (B i) γ h') x := by
    funext k
    rw [pdB, h3.fderiv_eq]
    rfl
  obtain ⟨g1, g2, g3, g4⟩ := hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rwa [← h2.self_of_nhds]
  · unfold solR at g2 ⊢
    rwa [← h2.self_of_nhds]
  · rwa [← h3.self_of_nhds]
  · rwa [← heq i hi, ← h3.self_of_nhds, ← h4]

end Local

/-- The conditions persist under small changes of all parameters. -/
theorem exists_perturb [IsManifold (𝓡 2) ∞ M] [T2Space M] {B : ι → Finset ι} {γ h h' : Ten M}
    (hγ : IsSmoothSym γ) (hh : IsSmoothSym h) (hh' : IsSmoothSym h')
    (h0 : ∀ i, ∀ x ∈ closedBall (S.tri i).c ((S.tri i).R + (S.tri i).δ),
      S.Good B γ h h' (fun _ => 0) i x) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i ∧ ε i ≤ (S.tri i).δ) ∧ ∀ θ : ι → ℝ × E 2,
      (∀ i, |(θ i).1| < ε i ∧ ‖(θ i).2‖ < ε i) → ∀ i,
        ∀ x ∈ closedBall (S.tri i).c ((S.tri i).R + (S.tri i).δ), S.Good B γ h h' θ i x := by
  have hfin : ∀ i, {j | ((S.tri j).big ∩ (S.tri i).big).Nonempty}.Finite := fun i =>
    S.lf.finite_nonempty_inter_compact (S.tri i).isCompact_big
  set J : ι → Finset ι := fun i => (hfin i).toFinset with hJdef
  have hJ : ∀ i j, j ∈ J i ↔ ((S.tri j).big ∩ (S.tri i).big).Nonempty := fun i j =>
    (hfin i).mem_toFinset
  have hsymm : ∀ i j, j ∈ J i ↔ i ∈ J j := fun i j => by rw [hJ, hJ, inter_comm]
  have hself : ∀ i, i ∈ J i := fun i => by
    rw [hJ, inter_self]
    refine ⟨_, (S.tri i).c, mem_closedBall_self ?_, rfl⟩
    linarith [(S.tri i).R_pos, (S.tri i).δ_pos]
  have hoff : ∀ i, ∀ x ∈ closedBall (S.tri i).c ((S.tri i).R + (S.tri i).δ), ∀ j ∉ J i,
      (S.tri i).φ.symm x ∉ (S.tri j).big := fun i x hx j hj hmem =>
    hj ((hJ i j).2 ⟨_, hmem, x, hx, rfl⟩)
  have hlocal : ∀ i, ∃ e > 0, ∀ ϑ : J i → ℝ × E 2, ‖ϑ‖ < e →
      ∀ x ∈ closedBall (S.tri i).c ((S.tri i).R + (S.tri i).δ),
        S.Good B γ h h' (ext (J i) ϑ) i x := by
    intro i
    have h1 := (isCompact_closedBall (S.tri i).c
      ((S.tri i).R + (S.tri i).δ)).eventually_forall_of_forall_eventually (x₀ := (0 : J i → ℝ × E 2))
      (P := fun ϑ x => S.Good B γ h h' (ext (J i) ϑ) i x) fun x hx => by
        refine eventually_good hγ hh hh' hx (hoff i x hx) ?_
        have : ext (J i) (0 : J i → ℝ × E 2) = fun _ => 0 := funext (ext_zero _)
        rw [this]
        exact h0 i x hx
    obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨e, he, fun ϑ hϑ => h2 (by simpa [dist_eq_norm] using hϑ)⟩
  choose e he hgood using hlocal
  have hmin : ∀ (δ : ℝ) (_ : 0 < δ) (s : Finset ι), ∃ ε > 0, ε ≤ δ ∧ ∀ i ∈ s, ε ≤ e i := by
    intro δ hδ s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨δ, hδ, le_rfl, by simp⟩
    | insert a s _ ih =>
      obtain ⟨ε, h1, h2, h3⟩ := ih
      refine ⟨min ε (e a), lt_min h1 (he a), (min_le_left _ _).trans h2, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h3 i hi)
  choose ε hε using fun j => hmin (S.tri j).δ (S.tri j).δ_pos (J j)
  refine ⟨ε, fun i => ⟨(hε i).1, (hε i).2.1⟩, fun θ hθ i x hx => ?_⟩
  have hadm : S.Adm θ := fun j =>
    ⟨(hθ j).1.trans_le (hε j).2.1, (hθ j).2.trans_le (hε j).2.1⟩
  have hadm' : S.Adm (ext (J i) fun j => θ j) := fun j => by
    by_cases h : j ∈ J i
    · rw [ext_mem _ h]
      exact hadm j
    · rw [ext_notMem _ h]
      simpa using (S.tri j).δ_pos
  have h1 : ‖fun j : J i => θ j‖ < e i := by
    refine (pi_norm_lt_iff (he i)).2 fun j => ?_
    have h2 := (hε j).2.2 i ((hsymm i j).1 j.2)
    rw [Prod.norm_def]
    exact max_lt ((hθ j).1.trans_le h2) ((hθ j).2.trans_le h2)
  exact good_congr (hself i) ((S.tri i).closedBall_subset_target hx) (hoff i x hx) hadm' hadm
    (fun j hj => ext_mem _ hj) (hgood i _ h1 x hx)

end SurfaceEmbedding.Decomposition.Sys
