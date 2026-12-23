-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.RealizationCq.Bounds
public import SurfaceEmbedding.Proofs.TensorBasics
public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Asymptotics

@[expose] public section

/-!
# Bounds for operators that are polynomial above order two

If `j²G = O_s(1)`, then the derivatives of order `k` of `A(G)(x, θ)` in the position and the phase are
`O(s^(-k-e))`, where `e` depends only on the operator.
-/

namespace SurfaceEmbedding.RealizationCq

open Set Topology Filter
open scoped ContDiff

section Linear

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

/-- The derivatives of positive order of a linear map are bounded by its norm. -/
theorem norm_iteratedFDeriv_clm_le (L : V →L[ℝ] X) {i : ℕ} (hi : 1 ≤ i) (x : V) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ ‖L‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [← norm_iteratedFDeriv_fderiv]
  have h1 : fderiv ℝ L = fun _ => L := funext fun x => L.fderiv
  rw [h1]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hj.ne']
    simp

end Linear

section Weights

/-- The weights `s^(-k-e)`. -/
noncomputable def sw (s : ℝ → ℝ) (e : ℕ) (k : ℕ) (z : ℝ) : ℝ := (s z ^ (k + e))⁻¹

/-- A scale: positive and at most one. -/
def Scale (s : ℝ → ℝ) : Prop := ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < s z ∧ s z ≤ 1

variable {s : ℝ → ℝ}

theorem sw_nonneg (hs : Scale s) (e : ℕ) : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ sw s e k z :=
  hs.mono fun _ hz _ => inv_nonneg.2 (pow_nonneg hz.1.le _)

theorem inv_pow_le {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) {i j : ℕ} (hij : i ≤ j) :
    (r ^ i)⁻¹ ≤ (r ^ j)⁻¹ :=
  inv_anti₀ (pow_pos h0 _) (pow_le_pow_of_le_one h0.le h1 hij)

theorem mono_sw (hs : Scale s) (e : ℕ) : Mono (sw s e) := by
  filter_upwards [hs, sw_nonneg hs e] with z hz h0
  exact ⟨h0, fun i j hij => inv_pow_le hz.1 hz.2 (by omega)⟩

variable {V X Y Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {m : ℕ∞} {K : Set V}

theorem Fam.sw_mono (hs : Scale s) {e e' : ℕ} (he : e ≤ e') {u : ℝ → V → X} (h : Fam m (sw s e) K u) :
    Fam m (sw s e') K u := by
  refine h.mono (A := fun _ => 1) le_rfl subset_rfl fun k _ => ?_
  filter_upwards [hs, sw_nonneg hs e] with z hz h0
  exact ⟨h0 k, by rw [one_mul]; exact inv_pow_le hz.1 hz.2 (by omega)⟩

theorem Fam.one_sw (hs : Scale s) {u : ℝ → V → X} (h : Fam m one K u) (e : ℕ) : Fam m (sw s e) K u := by
  refine h.mono (A := fun _ => 1) le_rfl subset_rfl fun k _ => ?_
  filter_upwards [hs] with z hz
  exact ⟨zero_le_one, by rw [one_mul]; simpa [one, sw] using inv_pow_le hz.1 hz.2 (Nat.zero_le (k + e))⟩

theorem Fam.sw_fderiv {e : ℕ} {u : ℝ → V → X} (h : Fam ⊤ (sw s e) K u) :
    Fam ⊤ (sw s (e + 1)) K fun z => _root_.fderiv ℝ (u z) := by
  have h1 := h.fderiv
  have h2 : (fun k => sw s e (k + 1)) = sw s (e + 1) := by
    funext k z
    rw [sw, sw]
    congr 2
    omega
  rwa [h2] at h1

theorem Fam.sw_bilinear (hs : Scale s) (B : X →L[ℝ] Y →L[ℝ] Z) {e e' : ℕ} {u : ℝ → V → X}
    {w : ℝ → V → Y} (hu : Fam m (sw s e) K u) (hw : Fam m (sw s e') K w) :
    Fam m (sw s (e + e')) K fun z x => B (u z x) (w z x) := by
  refine hu.bilinear B hw (sw_nonneg hs e) (sw_nonneg hs e') (.of_forall fun z i j => le_of_eq ?_)
  rw [sw, sw, sw, ← mul_inv, ← pow_add]
  congr 2
  omega

theorem Fam.list_sum {ι : Type*} {b : ℕ → ℝ → ℝ} (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ b k z)
    {w : ι → ℝ → V → X} (l : List ι) (h : ∀ i ∈ l, Fam m b K (w i)) :
    Fam m b K fun z x => (l.map fun i => w i z x).sum := by
  induction l with
  | nil => simpa using Fam.zero hb
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem Fam.list_prod {ι : Type*} (hs : Scale s) {w : ι → ℝ → V → ℝ} {e : ι → ℕ} (l : List ι)
    (h : ∀ i ∈ l, Fam m (sw s (e i)) K (w i)) :
    Fam m (sw s (l.map e).sum) K fun z x => (l.map fun i => w i z x).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil]
    refine Fam.one_sw hs ⟨.of_forall fun _ _ _ => contDiffAt_const, fun k _ => ⟨1, .of_forall ?_⟩⟩ 0
    intro z x _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [norm_iteratedFDeriv_zero]; simp [one]
    · rw [iteratedFDeriv_const_of_ne hk.ne']
      simp [one]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact Fam.sw_bilinear hs (ContinuousLinearMap.mul ℝ ℝ) (h i (by simp))
      (ih fun j hj => h j (by simp [hj]))

/-- The composition with a fixed linear map. -/
theorem Fam.comp_clm {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {b : ℕ → ℝ → ℝ}
    {u : ℝ → V → X} (hu : Fam m b K u) (hb : Mono b) (L : V' →L[ℝ] V) {S : Set V'}
    (hS : ∀ x ∈ S, L x ∈ K) : Fam m b S fun z x => u z (L x) := by
  have h2 := hu.comp (ψ := fun _ => L) (r := fun _ => 1) hb (.of_forall fun _ => zero_le_one)
    (.of_forall fun _ x hx => ⟨L.contDiff.contDiffAt, hS x hx⟩) fun i hi _ =>
      ⟨‖L‖, .of_forall fun _ x _ => by simpa using norm_iteratedFDeriv_clm_le L hi x⟩
  simpa using h2

end Weights

section Jets

/-- Evaluation of a second derivative at two vectors. -/
noncomputable def ev2 {n : ℕ} (i j : Fin 2) : (E 2 →L[ℝ] E 2 →L[ℝ] E n) →L[ℝ] E n :=
  (ContinuousLinearMap.apply ℝ (E n) (e j)).comp (ContinuousLinearMap.apply ℝ (E 2 →L[ℝ] E n) (e i))

/-- The part of the 2-jet that depends on the first derivative. -/
noncomputable def jetL₁ : (E 2 →L[ℝ] E 4) →L[ℝ] (Fin 5 → E 4) :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.apply ℝ (E 4) (e 0),
    ContinuousLinearMap.apply ℝ (E 4) (e 1), 0, 0, 0]

/-- The part of the 2-jet that depends on the second derivative. -/
noncomputable def jetL₂ : (E 2 →L[ℝ] E 2 →L[ℝ] E 4) →L[ℝ] (Fin 5 → E 4) :=
  ContinuousLinearMap.pi ![0, 0, ev2 0 0, ev2 0 1, ev2 1 1]

theorem pdv_pdv_eq {n : ℕ} {G : E 2 → E n} {x : E 2} (h : DifferentiableAt ℝ (fderiv ℝ G) x)
    (i j : Fin 2) : pdv i (pdv j G) x = fderiv ℝ (fderiv ℝ G) x (e i) (e j) := by
  have h2 := fderiv_clm_apply h (differentiableAt_const (e j))
  change fderiv ℝ (fun y => fderiv ℝ G y (e j)) x (e i) = _
  rw [h2]
  simp

theorem jet_eq {G : E 2 → E 4} {x : E 2} (h : DifferentiableAt ℝ (fderiv ℝ G) x) :
    jet G x = jetL₁ (fderiv ℝ G x) + jetL₂ (fderiv ℝ (fderiv ℝ G) x) := by
  funext i
  fin_cases i
  · exact (add_zero _).symm
  · exact (add_zero _).symm
  · exact (pdv_pdv_eq h 0 0).trans (zero_add _).symm
  · exact (pdv_pdv_eq h 0 1).trans (zero_add _).symm
  · exact (pdv_pdv_eq h 1 1).trans (zero_add _).symm

theorem eventually_differentiableAt_fderiv {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {G : V → X} {x : V} (h : ContDiffAt ℝ ∞ G x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fderiv ℝ G) y := by
  obtain ⟨t, hto, hxt, ht⟩ := exists_open_contDiffOn h 2
  filter_upwards [hto.mem_nhds hxt] with y hy
  have h1 : ContDiffAt ℝ (2 : ℕ) G y := ht.contDiffAt (hto.mem_nhds hy)
  exact (h1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)

variable {s : ℝ → ℝ} {K : Set (E 2)} {G : ℝ → E 2 → E 4}

/-- The 2-jets of a family with `j²G = O_s(1)`. -/
theorem fam_jet (hs : Scale s) (h : Fam ⊤ (jetWt s) K G) : Fam ⊤ (sw s 0) K fun z => jet (G z) := by
  have h1 : Fam ⊤ (sw s 0) K fun z => fderiv ℝ (G z) := by
    refine h.fderiv.mono (A := fun _ => 1) le_rfl subset_rfl fun k _ => ?_
    filter_upwards [hs] with z hz
    refine ⟨div_nonneg zero_le_one (pow_nonneg hz.1.le _), ?_⟩
    rw [one_mul, jetWt, one_div]
    exact inv_pow_le hz.1 hz.2 (by omega)
  have h2 : Fam ⊤ (sw s 0) K fun z => fderiv ℝ (fderiv ℝ (G z)) := by
    refine h.fderiv.fderiv.mono (A := fun _ => 1) le_rfl subset_rfl fun k _ => ?_
    filter_upwards [hs] with z hz
    refine ⟨div_nonneg zero_le_one (pow_nonneg hz.1.le _), ?_⟩
    rw [one_mul, jetWt, one_div]
    exact inv_pow_le hz.1 hz.2 (by omega)
  refine ((h1.clm jetL₁).add (h2.clm jetL₂)).congr ?_
  filter_upwards [h.smooth] with z hz x hx
  filter_upwards [eventually_differentiableAt_fderiv (hz x hx)] with y hy
  rw [jet_eq hy]

/-- Iterated partial derivatives shift the weights. -/
theorem fam_pdvs {n : ℕ} {b : ℕ → ℝ → ℝ} {u : ℝ → E 2 → E n} (h : Fam ⊤ b K u) (l : List (Fin 2)) :
    Fam ⊤ (fun k => b (k + l.length)) K fun z => pdvs l (u z) := by
  induction l with
  | nil => simpa [pdvs] using h
  | cons i l ih =>
    have h1 := ih.fderiv.clm (ContinuousLinearMap.apply ℝ (E n) (e i))
    have h2 : (fun k => b (k + (i :: l).length)) = fun k => b (k + 1 + l.length) := by
      funext k
      rw [List.length_cons]
      congr 1
      omega
    rw [h2]
    exact h1

theorem fam_factor (hs : Scale s) (h : Fam ⊤ (jetWt s) K G) (f : JetFactor) :
    Fam ⊤ (sw s f.word.length) K fun z x => f.eval (G z) x := by
  refine ((fam_pdvs h f.word).clm (EuclideanSpace.proj (𝕜 := ℝ) f.comp)).mono (A := fun _ => 1) le_rfl
    subset_rfl fun k _ => ?_
  filter_upwards [hs] with z hz
  refine ⟨div_nonneg zero_le_one (pow_nonneg hz.1.le _), ?_⟩
  rw [one_mul, jetWt, one_div]
  exact inv_pow_le hz.1 hz.2 (by omega)

end Jets

section Coefficients

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N Q : Set PosJet} {K : Set (E 2)}

/-- A smooth function that is periodic in the phase has bounded derivatives over compact sets. -/
theorem fam_periodic {m : ℕ∞} {c : PosJet → ℝ → X} (hN : IsOpen N)
    (hc : ContDiffOn ℝ ∞ (fun w : PosJet × ℝ => c w.1 w.2) (N ×ˢ univ))
    (hp : ∀ j ∈ N, Function.Periodic (c j) (2 * Real.pi)) (hQ : IsCompact Q) (hQN : Q ⊆ N) :
    Fam m one (Q ×ˢ (univ : Set ℝ)) fun _ (w : PosJet × ℝ) => c w.1 w.2 := by
  have hs : ∀ w ∈ Q ×ˢ (univ : Set ℝ), ContDiffAt ℝ ∞ (fun w : PosJet × ℝ => c w.1 w.2) w :=
    fun w hw => hc.contDiffAt ((hN.prod isOpen_univ).mem_nhds ⟨hQN hw.1, hw.2⟩)
  refine ⟨.of_forall fun _ => hs, fun k hk => ?_⟩
  obtain ⟨C, hC⟩ := (fam_const (m := m) (hQ.prod (isCompact_Icc (a := 0) (b := 2 * Real.pi)))
    fun w hw => hs w ⟨hw.1, mem_univ _⟩).bound k hk
  refine ⟨C, hC.mono fun z hz w hw => ?_⟩
  obtain ⟨i, hi, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos w.2 0
  set a : PosJet × ℝ := (0, i • (2 * Real.pi)) with ha
  have h1 : (fun w : PosJet × ℝ => c w.1 w.2) =ᶠ[𝓝 w] fun w => c (w + a).1 (w + a).2 := by
    filter_upwards [(hN.prod isOpen_univ).mem_nhds (⟨hQN hw.1, hw.2⟩ : w ∈ N ×ˢ univ)] with y hy
    simp only [ha, Prod.fst_add, Prod.snd_add, add_zero]
    exact ((hp y.1 hy.1).zsmul i y.2).symm
  rw [(h1.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_comp_add_right (f := fun w : PosJet × ℝ => c w.1 w.2) k a w]
  refine hz (w + a) ⟨by simpa [ha] using hw.1, ?_⟩
  simp only [ha, Prod.snd_add]
  exact ⟨hi.1, by simpa using hi.2.le⟩

/-- The derivatives of the position, the 2-jet and the phase. -/
theorem jets_deriv {s : ℝ → ℝ} (hs : Scale s) {G : ℝ → E 2 → E 4} (h : Fam ⊤ (jetWt s) K G) :
    (∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ w ∈ K ×ˢ (univ : Set ℝ),
      ContDiffAt ℝ ∞ (fun w : E 2 × ℝ => (((w.1, jet (G z) w.1), w.2) : PosJet × ℝ)) w) ∧
    ∀ i : ℕ, 1 ≤ i → ∃ C, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ w ∈ K ×ˢ (univ : Set ℝ),
      ‖iteratedFDeriv ℝ i (fun w : E 2 × ℝ => (((w.1, jet (G z) w.1), w.2) : PosJet × ℝ)) w‖ ≤
        C * (s z)⁻¹ ^ i := by
  let L₁ : E 2 × ℝ →L[ℝ] PosJet × ℝ := ((ContinuousLinearMap.fst ℝ (E 2) ℝ).prod 0).prod
    (ContinuousLinearMap.snd ℝ (E 2) ℝ)
  let L₂ : (Fin 5 → E 4) →L[ℝ] PosJet × ℝ :=
    (ContinuousLinearMap.inl ℝ PosJet ℝ).comp (ContinuousLinearMap.inr ℝ (E 2) (Fin 5 → E 4))
  have h1 : Fam ⊤ (sw s 0) (K ×ˢ (univ : Set ℝ)) fun z (w : E 2 × ℝ) => L₂ (jet (G z) w.1) :=
    ((fam_jet hs h).comp_clm (mono_sw hs 0) (ContinuousLinearMap.fst ℝ (E 2) ℝ)
      fun w hw => hw.1).clm L₂
  have h2 : ∀ z, (fun w : E 2 × ℝ => (((w.1, jet (G z) w.1), w.2) : PosJet × ℝ)) =
      fun w => L₁ w + L₂ (jet (G z) w.1) := by
    intro z
    funext w
    simp [L₁, L₂]
  simp only [h2]
  refine ⟨h1.smooth.mono fun z hz w hw => L₁.contDiff.contDiffAt.add (hz w hw), fun i hi => ?_⟩
  obtain ⟨C, hC⟩ := h1.bound i le_top
  refine ⟨‖L₁‖ + C, ?_⟩
  filter_upwards [hC, h1.smooth, hs] with z h3 h4 h5 w hw
  have h6 : iteratedFDeriv ℝ i (fun w => L₁ w + L₂ (jet (G z) w.1)) w =
      iteratedFDeriv ℝ i L₁ w + iteratedFDeriv ℝ i (fun w : E 2 × ℝ => L₂ (jet (G z) w.1)) w :=
    iteratedFDeriv_add_apply L₁.contDiff.contDiffAt ((h4 w hw).of_le (by exact_mod_cast le_top))
  rw [h6, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_iteratedFDeriv_clm_le L₁ hi w).trans (le_mul_of_one_le_right (norm_nonneg _) ?_)
    exact one_le_pow₀ ((one_le_inv₀ h5.1).2 h5.2)
  · simpa [sw] using h3 w hw

end Coefficients

section Operators

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {d : CoordDisk M}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N Q : Set PosJet} {K : Set (E 2)}

/-- A bound for the number of derivatives above order two in the terms of an operator. -/
def excess (A : JetOp d N X) : ℕ :=
  (A.terms.map fun t => (t.factors.map fun f => f.word.length).sum).sum

theorem fam_eval {s : ℝ → ℝ} (hs : Scale s) {G : ℝ → E 2 → E 4} (h : Fam ⊤ (jetWt s) K G)
    (hN : IsOpen N) (hQ : IsCompact Q) (hQN : Q ⊆ N)
    (hG : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ K, (x, jet (G z) x) ∈ Q) (A : JetOp d N X) :
    Fam ⊤ (sw s (excess A)) (K ×ˢ (univ : Set ℝ)) fun z (w : E 2 × ℝ) => A.eval (G z) w.1 w.2 := by
  refine Fam.list_sum (sw_nonneg hs _) A.terms fun t ht => ?_
  have h1 := (Fam.list_prod hs t.factors (m := ⊤) (K := K) fun f _ => fam_factor hs h f).comp_clm
    (mono_sw hs _) (ContinuousLinearMap.fst ℝ (E 2) ℝ) (S := K ×ˢ (univ : Set ℝ)) fun w hw => hw.1
  obtain ⟨h2, h3⟩ := jets_deriv hs h
  have h4 := (fam_periodic (m := ⊤) hN (A.smooth t ht) (A.periodic t ht) hQ hQN).comp
    (S := K ×ˢ (univ : Set ℝ))
    (ψ := fun z (w : E 2 × ℝ) => (((w.1, jet (G z) w.1), w.2) : PosJet × ℝ)) (r := fun z => (s z)⁻¹)
    mono_one (hs.mono fun z hz => inv_nonneg.2 hz.1.le)
    (by filter_upwards [h2, hG] with z h5 h6 w hw using ⟨h5 w hw, h6 _ hw.1, mem_univ _⟩)
    fun i hi _ => h3 i hi
  have h5 : Fam ⊤ (sw s 0) (K ×ˢ (univ : Set ℝ)) fun z (w : E 2 × ℝ) =>
      t.coeff (w.1, jet (G z) w.1) w.2 := by
    refine h4.mono (A := fun _ => 1) le_rfl subset_rfl fun k _ => ?_
    filter_upwards [hs] with z hz
    have h6 := inv_nonneg.2 hz.1.le
    exact ⟨mul_nonneg zero_le_one (pow_nonneg h6 k), by simp [one, sw]⟩
  have h6 := Fam.sw_bilinear hs (ContinuousLinearMap.lsmul ℝ ℝ) h1 h5
  refine Fam.sw_mono hs ?_ h6
  rw [add_zero]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ht)

end Operators

end SurfaceEmbedding.RealizationCq
