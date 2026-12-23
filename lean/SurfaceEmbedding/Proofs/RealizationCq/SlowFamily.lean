-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.RealizationCq.Transfer

@[expose] public section

/-!
# Slowly varying families

A slow family converges to `F` in `C²` and satisfies `j²G = O_s(1)`. The mean operators and the perturbed
metric map have bounds along such a family. The rules for families of maps and tensors on the surface are
collected here, with powers of the parameter as scales.
-/

namespace SurfaceEmbedding.RealizationCq

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section Powers

/-- The power `zᵃ` as a function of the parameter. -/
noncomputable def pw (a : ℝ) (z : ℝ) : ℝ := z ^ a

theorem eventually_unit : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < z ∧ z < 1 := Ioo_mem_nhdsGT zero_lt_one

theorem pw_pos (a : ℝ) {z : ℝ} (hz : 0 < z) : 0 < pw a z := Real.rpow_pos_of_pos hz a

theorem pw_le {a a' : ℝ} (h : a ≤ a') {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) : pw a' z ≤ pw a z :=
  Real.rpow_le_rpow_of_exponent_ge hz hz1 h

theorem pw_zero : pw 0 = fun _ => 1 := funext fun z => Real.rpow_zero z

theorem pw_one : pw 1 = id := funext fun z => Real.rpow_one z

theorem pw_add (a a' : ℝ) {z : ℝ} (hz : 0 < z) : pw (a + a') z = pw a z * pw a' z := Real.rpow_add hz a a'

theorem pw_sub (a a' : ℝ) {z : ℝ} (hz : 0 < z) : pw (a - a') z = pw a z / pw a' z := Real.rpow_sub hz a a'

theorem pw_neg (a : ℝ) {z : ℝ} (hz : 0 < z) : pw (-a) z = (pw a z)⁻¹ := Real.rpow_neg hz.le a

theorem pw_pow (a : ℝ) (k : ℕ) {z : ℝ} (hz : 0 < z) : pw a z ^ k = pw (a * k) z := by
  rw [pw, pw, Real.rpow_mul hz.le, Real.rpow_natCast]

theorem pw_natCast (k : ℕ) (z : ℝ) : pw k z = z ^ k := Real.rpow_natCast z k

theorem scale_pw {a : ℝ} (ha : 0 ≤ a) : Scale (pw a) :=
  eventually_unit.mono fun _ hz => ⟨pw_pos a hz.1, Real.rpow_le_one hz.1.le hz.2.le ha⟩

theorem tendsto_pw {a : ℝ} (ha : 0 < a) : Tendsto (pw a) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (pw a) (𝓝 0) (𝓝 (pw a 0)) := (Real.continuous_rpow_const ha.le).tendsto 0
  rw [pw, Real.zero_rpow ha.ne'] at h1
  exact h1.mono_left nhdsWithin_le_nhds

theorem unif_of_le {V X : Type*} [NormedAddCommGroup X] {f : ℝ → V → X} {K : Set V} {g : ℝ → ℝ}
    (h : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ‖f z x‖ ≤ g z) (hg : Tendsto g (𝓝[>] 0) (𝓝 0)) :
    TendstoUniformlyOn f 0 (𝓝[>] 0) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h, hg.eventually_lt_const hε] with z h1 h2 x hx
  rw [dist_comm, dist_eq_norm, Pi.zero_apply, sub_zero]
  exact (h1 x hx).trans_lt h2

end Powers

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {m : ℕ∞} {b b₁ : ℕ → ℝ → ℝ}

section Algebra

theorem MFam.add {n : ℕ} {f g : ℝ → M → E n} (hf : MFam m b f) (hg : MFam m b g) :
    MFam m b fun z p => f z p + g z p := fun φ hφ K hK hKc =>
  (hf φ hφ K hK hKc).add (hg φ hφ K hK hKc)

theorem MFam.mono {n : ℕ} {f : ℝ → M → E n} (h : MFam m b f) {m' : ℕ∞} (hm : m' ≤ m) {A : ℕ → ℝ}
    (hb : ∀ k : ℕ, (k : ℕ∞) ≤ m' → ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ b k z ∧ b k z ≤ A k * b₁ k z) :
    MFam m' b₁ f := fun φ hφ K hK hKc => (h φ hφ K hK hKc).mono hm subset_rfl hb

theorem MFam.sum {n : ℕ} {ι : Type*} {s : Finset ι} {w : ι → ℝ → M → E n}
    (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ b k z) (h : ∀ i ∈ s, MFam m b (w i)) :
    MFam m b fun z p => ∑ i ∈ s, w i z p := fun φ hφ K hK hKc =>
  Fam.sum hb fun i hi => h i hi φ hφ K hK hKc

theorem MFam.smul {n : ℕ} {f : ℝ → M → E n} (h : MFam m b f) (c : ℝ → ℝ) :
    MFam m (fun k z => |c z| * b k z) fun z p => c z • f z p := fun φ hφ K hK hKc =>
  (h φ hφ K hK hKc).smul c

theorem mfam_fixed {n : ℕ} {f : M → E n} (hf : Smooth f) : MFam m one fun _ => f :=
  fun _ hφ _ hK hKc => fam_const hKc fun _ hx => contDiffAt_read hf hφ (hK hx)

theorem TFam.add {S T : ℝ → Ten M} (hS : TFam m b S) (hT : TFam m b T) : TFam m b fun z => S z + T z :=
  fun φ hφ K hK hKc i j => (hS φ hφ K hK hKc i j).add (hT φ hφ K hK hKc i j)

theorem TFam.sub {S T : ℝ → Ten M} (hS : TFam m b S) (hT : TFam m b T) : TFam m b fun z => S z - T z :=
  fun φ hφ K hK hKc i j => (hS φ hφ K hK hKc i j).sub (hT φ hφ K hK hKc i j)

theorem TFam.mono {T : ℝ → Ten M} (h : TFam m b T) {m' : ℕ∞} (hm : m' ≤ m) {A : ℕ → ℝ}
    (hb : ∀ k : ℕ, (k : ℕ∞) ≤ m' → ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ b k z ∧ b k z ≤ A k * b₁ k z) :
    TFam m' b₁ T := fun φ hφ K hK hKc i j => (h φ hφ K hK hKc i j).mono hm subset_rfl hb

theorem TFam.smul {T : ℝ → Ten M} (h : TFam m b T) (c : ℝ → ℝ) :
    TFam m (fun k z => |c z| * b k z) fun z => c z • T z := fun φ hφ K hK hKc i j =>
  (h φ hφ K hK hKc i j).smul c

theorem TFam.zero (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ b k z) : TFam m b fun _ => (0 : Ten M) :=
  fun _ _ _ _ _ _ _ => Fam.zero hb

theorem TFam.sum {ι : Type*} {s : Finset ι} {w : ι → ℝ → Ten M}
    (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ b k z) (h : ∀ i ∈ s, TFam m b (w i)) :
    TFam m b fun z => ∑ i ∈ s, w i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TFam.zero hb
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem TFam.congr {S T : ℝ → Ten M} (h : TFam m b T) (he : ∀ᶠ z in 𝓝[>] (0 : ℝ), S z = T z) :
    TFam m b S := fun φ hφ K hK hKc i j => (h φ hφ K hK hKc i j).congr
  (he.mono fun z hz x _ => by rw [hz])

theorem tfam_fixed {T : Ten M} (hT : IsSmoothSym T) : TFam m one fun _ => T :=
  fun φ hφ _ hK hKc i j => fam_const hKc fun _ hx =>
    (hT.2 φ hφ i j).contDiffAt (φ.open_target.mem_nhds (hK hx))

theorem tenTendsto_of_bound {H T : ℝ → Ten M} {h₀ : Ten M} (hT : TenBound m b T)
    (hb : Tendsto (b 0) (𝓝[>] 0) (𝓝 0)) (h : ∀ᶠ z in 𝓝[>] (0 : ℝ), H z = h₀ + T z) :
    TenTendsto H h₀ := by
  intro φ hφ K hK hKc i j
  obtain ⟨C, hC⟩ := hT φ hφ K hK hKc i j 0 (by simp)
  refine unif_of_le (g := fun z => C * b 0 z) ?_ (by simpa using hb.const_mul C)
  filter_upwards [hC, h] with z h1 h2 x hx
  have h3 := h1 x hx
  rw [norm_iteratedFDeriv_zero] at h3
  have h4 : tenMat (H z) φ x i j - tenMat h₀ φ x i j = tenMat (T z) φ x i j := by
    rw [h2]
    exact add_sub_cancel_left _ _
  rwa [h4]

/-- A small change keeps the convergence with derivatives. -/
theorem tendstoCq_add {n q : ℕ} {G U : ℝ → M → E n} {F : M → E n} {S : Set M} (h : TendstoCq q G F S)
    (hF : Smooth F) (hG : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z)) (hU : MFam m b U) (hq : (q : ℕ∞) ≤ m)
    (hb : ∀ k ≤ q, Tendsto (b k) (𝓝[>] 0) (𝓝 0)) : TendstoCq q (fun z p => G z p + U z p) F S := by
  intro φ hφ K hK hKc k hk
  obtain ⟨C, hC⟩ := (hU φ hφ K hK hKc).bound k ((Nat.cast_le.2 hk).trans hq)
  have h1 : TendstoUniformlyOn (fun z x => iteratedFDeriv ℝ k (fun y => U z (φ.symm y)) x) 0 (𝓝[>] 0)
      (K ∩ φ.symm ⁻¹' S) :=
    unif_of_le (g := fun z => C * b k z) (hC.mono fun z hz x hx => hz x hx.1)
      (by simpa using (hb k hk).const_mul C)
  have h2 := (h φ hφ K hK hKc k hk).add h1
  rw [add_zero] at h2
  refine h2.congr ?_
  filter_upwards [hG, (hU φ hφ K hK hKc).smooth] with z hz hz' x hx
  have h3 : (fun y => G z (φ.symm y) + U z (φ.symm y) - F (φ.symm y)) =
      fun y => (G z (φ.symm y) - F (φ.symm y)) + U z (φ.symm y) := by
    funext y
    abel
  have h4 : ContDiffAt ℝ ∞ (fun y => G z (φ.symm y) - F (φ.symm y)) x :=
    (contDiffAt_read hz hφ (hK hx.1)).sub (contDiffAt_read hF hφ (hK hx.1))
  simp only [h3]
  exact (iteratedFDeriv_add_apply (h4.of_le (by exact_mod_cast le_top))
    ((hz' x hx.1).of_le (by exact_mod_cast le_top))).symm

theorem tendstoCq_self {n q : ℕ} (F : M → E n) (S : Set M) : TendstoCq q (fun _ => F) F S := by
  intro φ _ K _ _ k _
  refine unif_of_le (g := fun _ => 0) (.of_forall fun z x _ => ?_) tendsto_const_nhds
  simp only [sub_self]
  rw [iteratedFDeriv_fun_zero]
  simp

end Algebra

section Jets

theorem clm_sub {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (L : V →L[ℝ] X) (v w : V) : L (v - w) = L v - L w := map_sub L v w

theorem clm_bound {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (L : V →L[ℝ] X) : ∃ C > 0, ∀ v, ‖L v‖ ≤ C * ‖v‖ := L.bound

theorem jet_sub_eq {G F : E 2 → E 4} {x : E 2} (hG : ContDiffAt ℝ ∞ G x) (hF : ContDiffAt ℝ ∞ F x) :
    (fun y => jet G y - jet F y) =ᶠ[𝓝 x] fun y => jetL₁ (fderiv ℝ (fun y => G y - F y) y) +
      jetL₂ (fderiv ℝ (fderiv ℝ fun y => G y - F y) y) := by
  obtain ⟨s, hso, hxs, hs⟩ := exists_open_contDiffOn hG 2
  obtain ⟨t, hto, hxt, ht⟩ := exists_open_contDiffOn hF 2
  have ho := hso.inter hto
  have h1 : ∀ y ∈ s ∩ t, fderiv ℝ (fun y => G y - F y) y = fderiv ℝ G y - fderiv ℝ F y := fun y hy =>
    fderiv_fun_sub ((hs.contDiffAt (hso.mem_nhds hy.1)).differentiableAt (by simp))
      ((ht.contDiffAt (hto.mem_nhds hy.2)).differentiableAt (by simp))
  filter_upwards [ho.mem_nhds ⟨hxs, hxt⟩] with y hy
  have h2 : DifferentiableAt ℝ (fderiv ℝ G) y := ((hs.contDiffAt (hso.mem_nhds hy.1)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (fderiv ℝ F) y := ((ht.contDiffAt (hto.mem_nhds hy.2)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt (by simp)
  have h4 : fderiv ℝ (fderiv ℝ fun y => G y - F y) y =
      fderiv ℝ (fderiv ℝ G) y - fderiv ℝ (fderiv ℝ F) y := by
    have h5 : fderiv ℝ (fun y => G y - F y) =ᶠ[𝓝 y] fun y => fderiv ℝ G y - fderiv ℝ F y := by
      filter_upwards [ho.mem_nhds hy] with w hw using h1 w hw
    rw [h5.fderiv_eq]
    exact fderiv_fun_sub h2 h3
  rw [jet_eq h2, jet_eq h3, h1 y hy, h4, clm_sub jetL₁, clm_sub (V := E 2 →L[ℝ] E 2 →L[ℝ] E 4)
    (X := Fin 5 → E 4) jetL₂]
  abel

theorem norm_fderiv_fderiv {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (u : V → X) (x : V) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ = ‖iteratedFDeriv ℝ 2 u x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

end Jets

/-- A family that converges to `F` in `C²` with `j²G = O_s(1)`. -/
structure SlowFam (F : M → E 4) (s : ℝ → ℝ) (G : ℝ → M → E 4) : Prop where
  smooth : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (G z)
  bound : MapBound ⊤ (jetWt s) G
  conv : TendstoCq 2 G F univ

section Slow

variable {d : CoordDisk M} {N : Set PosJet} {F : M → E 4} {s : ℝ → ℝ} {G : ℝ → M → E 4}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem SlowFam.read (h : SlowFam F s G) (B : Box d N F) :
    Fam ⊤ (jetWt s) B.K fun z => d.read (G z) :=
  mfam_of_bound h.smooth h.bound d.coord d.coord_mem B.K B.K_subset B.isCompact_K

theorem SlowFam.near (h : SlowFam F s G) (hF : Smooth F) (B : Box d N F) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ B.K, (x, jet (d.read (G z)) x) ∈ B.Q := by
  have h1 := h.conv d.coord d.coord_mem B.K B.K_subset B.isCompact_K
  obtain ⟨C₁, hC₁, hL₁⟩ := clm_bound jetL₁
  obtain ⟨C₂, hC₂, hL₂⟩ := clm_bound (V := E 2 →L[ℝ] E 2 →L[ℝ] E 4) (X := Fin 5 → E 4) jetL₂
  have hC0 : 0 < C₁ + C₂ := by positivity
  have hδ : 0 < B.δ / (C₁ + C₂) := div_pos B.δ_pos hC0
  filter_upwards [h.smooth, Metric.tendstoUniformlyOn_iff.1 (h1 1 one_le_two) _ hδ,
    Metric.tendstoUniformlyOn_iff.1 (h1 2 le_rfl) _ hδ] with z h2 h3 h4 x hx
  refine B.near x hx _ ?_
  have h5 := h3 x ⟨hx, mem_univ _⟩
  have h6 := h4 x ⟨hx, mem_univ _⟩
  rw [dist_comm, dist_eq_norm, Pi.zero_apply, sub_zero] at h5 h6
  have h7 := (jet_sub_eq (contDiffAt_read h2 d.coord_mem (B.K_subset hx))
    (contDiffAt_read hF d.coord_mem (B.K_subset hx))).eq_of_nhds
  rw [norm_iteratedFDeriv_one] at h5
  rw [← norm_fderiv_fderiv] at h6
  change ‖jet (fun y => G z (d.coord.symm y)) x - jet (fun y => F (d.coord.symm y)) x‖ ≤ B.δ
  rw [h7]
  calc _ ≤ C₁ * (B.δ / (C₁ + C₂)) + C₂ * (B.δ / (C₁ + C₂)) := (norm_add_le _ _).trans (add_le_add
        ((hL₁ _).trans (mul_le_mul_of_nonneg_left h5.le hC₁.le))
        ((hL₂ _).trans (mul_le_mul_of_nonneg_left h6.le hC₂.le)))
    _ = B.δ := by field_simp

theorem eval_eq_zero (A : JetOp d N X) {G : E 2 → E 4} {x : E 2} (h : (x, jet G x) ∈ N)
    (hx : d.coord.symm x ∉ d.carrier) (θ : ℝ) : A.eval G x θ = 0 := by
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
  rw [JetTerm.eval, A.support t ht _ h hx, smul_zero]

/-- An operator along a slow family, as a function of the position and the phase. -/
theorem SlowFam.eval (h : SlowFam F s G) (hF : Smooth F) (hN : IsOpen N) (B : Box d N F) (hs : Scale s)
    (A : JetOp d N X) : Fam ⊤ (sw s (excess A)) (B.K ×ˢ (univ : Set ℝ))
      fun z (w : E 2 × ℝ) => A.eval (d.read (G z)) w.1 w.2 :=
  fam_eval hs (h.read B) hN B.isCompact_Q B.Q_subset (h.near hF B) A

/-- An operator along a slow family at the phase zero. -/
theorem SlowFam.eval_zero (h : SlowFam F s G) (hF : Smooth F) (hN : IsOpen N) (B : Box d N F)
    (hs : Scale s) (A : JetOp d N X) :
    Fam ⊤ (sw s (excess A)) B.K fun z x => A.eval (d.read (G z)) x 0 :=
  (h.eval hF hN B hs A).comp_clm (mono_sw hs _) (ContinuousLinearMap.inl ℝ (E 2) ℝ)
    fun _ hx => ⟨hx, mem_univ _⟩

theorem SlowFam.vanish (h : SlowFam F s G) (hF : Smooth F) (B : Box d N F) (A : JetOp d N X) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ B.K, d.coord.symm x ∉ d.carrier → ∀ θ,
      A.eval (d.read (G z)) x θ = 0 :=
  (h.near hF B).mono fun _ hz x hx hxd θ => eval_eq_zero A (B.Q_subset (hz x hx)) hxd θ

variable [IsManifold (𝓡 2) ∞ M] [T2Space M]

/-- The tensor of a mean operator along a slow family. -/
theorem SlowFam.tensor (h : SlowFam F s G) (hF : Smooth F) (hN : IsOpen N) (B : Box d N F)
    (hs : Scale s) (A : JetOp d N (Fin 2 → Fin 2 → ℝ)) :
    TFam ⊤ (sw s (excess A)) fun z => d.toTen (A.ext (G z) fun _ => 0) := by
  simp only [ext_zero]
  exact tfam_cut B (mono_sw hs _) (h.eval_zero hF hN B hs A)
    ((h.vanish hF B A).mono fun z hz x hx hxd => hz x hx hxd 0)

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem eval_symm {A : JetOp d N (Fin 2 → Fin 2 → ℝ)} (hA : A.IsSym) {G : E 2 → E 4} {x : E 2}
    (h : (x, jet G x) ∈ N) (θ : ℝ) (i j : Fin 2) : A.eval G x θ i j = A.eval G x θ j i := by
  have key : ∀ l : List (JetTerm (Fin 2 → Fin 2 → ℝ)), (∀ t ∈ l, t ∈ A.terms) →
      (l.map fun t => t.eval G x θ).sum i j = (l.map fun t => t.eval G x θ).sum j i := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons t l ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons, Pi.add_apply]
      rw [ih fun t ht => hl t (by simp [ht])]
      congr 1
      simp only [JetTerm.eval, Pi.smul_apply]
      rw [hA t (hl t (by simp)) _ h θ i j]
  exact key A.terms fun _ ht => ht

omit [T2Space M] in
theorem isSmoothSym_const_smul {T : Ten M} (hT : IsSmoothSym T) (c : ℝ) : IsSmoothSym (c • T) :=
  isSmoothSym_smul hT (c := fun _ => c) contMDiff_const

omit [IsManifold (𝓡 2) ∞ M] [T2Space M] in
theorem isSmoothSym_zero : IsSmoothSym (0 : Ten M) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => contDiffOn_const⟩

omit [T2Space M] in
theorem isSmoothSym_sum {ι : Type*} {s : Finset ι} {T : ι → Ten M} (h : ∀ i ∈ s, IsSmoothSym (T i)) :
    IsSmoothSym (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothSym_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem SlowFam.tensor_smooth (h : SlowFam F s G) (hF : Smooth F) (hN : IsOpen N) (B : Box d N F)
    (hs : Scale s) {A : JetOp d N (Fin 2 → Fin 2 → ℝ)} (hA : A.IsSym) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), IsSmoothSym (d.toTen (A.ext (G z) fun _ => 0)) := by
  filter_upwards [h.near hF B, (h.eval_zero hF hN B hs A).smooth] with z h3 h4
  rw [ext_zero]
  exact isSmoothSym_cut B h4 (fun x hx hxd => eval_eq_zero _ (B.Q_subset (h3 x hx)) hxd 0)
    fun x hx i j => eval_symm hA (B.Q_subset (h3 x hx)) 0 i j

/-- The perturbed metric of a slow family is a smooth symmetric tensor. -/
theorem SlowFam.pert_smooth (h : SlowFam F s G) (hF : Smooth F) (hN : IsOpen N) (B : Box d N F)
    (hs : Scale s) {A : ℕ → JetOp d N (Fin 2 → Fin 2 → ℝ)} (hA : ∀ r, (A r).IsSym) (n : ℕ)
    (ε : ℝ → ℝ) : ∀ᶠ z in 𝓝[>] (0 : ℝ), IsSmoothSym (pertMetric A n (ε z) (G z)) := by
  filter_upwards [h.smooth, (Finset.eventually_all (Finset.Icc 1 n)).2 fun r _ =>
    h.tensor_smooth hF hN B hs (hA r)] with z h2 h3
  exact (isSmoothSym_gam h2).add (isSmoothSym_sum fun r hr => isSmoothSym_const_smul (h3 r hr) _)

end Slow

end SurfaceEmbedding.RealizationCq
