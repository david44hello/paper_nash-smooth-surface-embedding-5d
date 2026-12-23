-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Expansion

@[expose] public section

/-!
# Calculus of derivative bounds

A family `u z` of functions has the weights `b` on `K` if its derivatives of order `k` are `O(b k z)`
uniformly on `K`. The rules for sums, products, derivatives and compositions are proved here. Leibniz' rule
and the formula for the derivatives of a composition come from Mathlib.
-/

namespace SurfaceEmbedding.RealizationCq

open Set Topology Filter
open scoped ContDiff Nat

variable {V V' X Y Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

section Pointwise

theorem exists_open_contDiffOn {f : V → X} {x : V} (h : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ∃ s, IsOpen s ∧ x ∈ s ∧ ContDiffOn ℝ n f s := by
  have h1 : ContDiffAt ℝ n f x := h.of_le (by exact_mod_cast le_top)
  obtain ⟨s, hs, hso, hxs⟩ := eventually_nhds_iff.1 (h1.eventually (by simp))
  exact ⟨s, hso, hxs, fun y hy => (hs y hy).contDiffWithinAt⟩

/-- The derivatives of a composition at a point. -/
theorem norm_iteratedFDeriv_comp_le_at {g : V → X} {f : V' → V} {x : V'} (hg : ContDiffAt ℝ ∞ g (f x))
    (hf : ContDiffAt ℝ ∞ f x) {n : ℕ} {C D : ℝ} (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ n ! * C * D ^ n := by
  obtain ⟨t, hto, hxt, ht⟩ := exists_open_contDiffOn hg n
  obtain ⟨s, hso, hxs, hs⟩ := exists_open_contDiffOn hf n
  have hs' : IsOpen (s ∩ f ⁻¹' t) := hs.continuousOn.isOpen_inter_preimage hso hto
  have hx : x ∈ s ∩ f ⁻¹' t := ⟨hxs, hxt⟩
  have h1 := norm_iteratedFDerivWithin_comp_le ht (hs.mono inter_subset_left) le_rfl hto.uniqueDiffOn
    hs'.uniqueDiffOn (fun y hy => hy.2) hx (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hto hxt]; exact hC i hi)
    (fun i h1 hi => by rw [iteratedFDerivWithin_of_isOpen i hs' hx]; exact hD i h1 hi)
  rwa [iteratedFDerivWithin_of_isOpen n hs' hx] at h1

/-- Leibniz' rule at a point. -/
theorem norm_iteratedFDeriv_bilinear_le_at (B : X →L[ℝ] Y →L[ℝ] Z) {f : V → X} {g : V → Y} {x : V}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => B (f y) (g y)) x‖ ≤ ‖B‖ * ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  obtain ⟨s, hso, hxs, hs⟩ := exists_open_contDiffOn hf n
  obtain ⟨t, hto, hxt, ht⟩ := exists_open_contDiffOn hg n
  have ho := hso.inter hto
  have hx : x ∈ s ∩ t := ⟨hxs, hxt⟩
  have h1 := B.norm_iteratedFDerivWithin_le_of_bilinear (hs.mono inter_subset_left)
    (ht.mono inter_subset_right) ho.uniqueDiffOn hx (n := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n ho hx] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDerivWithin_of_isOpen i ho hx, iteratedFDerivWithin_of_isOpen (n - i) ho hx]

theorem continuousAt_iteratedFDeriv {f : V → X} {x : V} (h : ContDiffAt ℝ ∞ f x) (n : ℕ) :
    ContinuousAt (iteratedFDeriv ℝ n f) x :=
  (h.iteratedFDeriv_right (m := 0) (i := n) (by simp)).continuousAt

end Pointwise

/-- A family that is smooth on `K` for small `z` and has the weights `b` up to order `m`. -/
structure Fam (m : ℕ∞) (b : ℕ → ℝ → ℝ) (K : Set V) (u : ℝ → V → X) : Prop where
  smooth : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ContDiffAt ℝ ∞ (u z) x
  bound : DerivBound m b K u

/-- Weights that are nonnegative and increase with the order. -/
def Mono (b : ℕ → ℝ → ℝ) : Prop :=
  ∀ᶠ z in 𝓝[>] (0 : ℝ), (∀ k, 0 ≤ b k z) ∧ ∀ i j, i ≤ j → b i z ≤ b j z

/-- The weights of bounded functions. -/
def one (_ : ℕ) (_ : ℝ) : ℝ := 1

theorem mono_one : Mono one := .of_forall fun _ => ⟨fun _ => zero_le_one, fun _ _ _ => le_rfl⟩

variable {m : ℕ∞} {b b₁ b₂ : ℕ → ℝ → ℝ} {K K' : Set V} {u v : ℝ → V → X}

theorem _root_.SurfaceEmbedding.DerivBound.uniform (h : DerivBound m b K u)
    (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ b k z) {n : ℕ} (hn : (n : ℕ∞) ≤ m) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ i ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ i (u z) x‖ ≤ C * b i z := by
  have h1 : ∀ i ∈ Finset.range (n + 1), ∃ C, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ i (u z) x‖ ≤ C * b i z := fun i hi =>
    h i ((Nat.cast_le.2 (Finset.mem_range_succ_iff.1 hi)).trans hn)
  choose! C hC using h1
  refine ⟨∑ i ∈ Finset.range (n + 1), |C i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  filter_upwards [(Finset.eventually_all _).2 hC, hb] with z hz hbz i hi x hx
  have hi' := Finset.mem_range_succ_iff.2 hi
  refine (hz i hi' x hx).trans (mul_le_mul_of_nonneg_right ?_ (hbz i))
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
    (fun _ _ => abs_nonneg _) hi')

theorem _root_.SurfaceEmbedding.DerivBound.mono (h : DerivBound m b K u) {m' : ℕ∞} (hm : m' ≤ m)
    (hK : K' ⊆ K) {A : ℕ → ℝ}
    (hb : ∀ k : ℕ, (k : ℕ∞) ≤ m' → ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ b k z ∧ b k z ≤ A k * b₁ k z) :
    DerivBound m' b₁ K' u := by
  intro k hk
  obtain ⟨C, hC⟩ := h k (hk.trans hm)
  refine ⟨|C| * A k, ?_⟩
  filter_upwards [hC, hb k hk] with z hz ⟨h0, hbz⟩ x hx
  calc _ ≤ C * b k z := hz x (hK hx)
    _ ≤ |C| * b k z := mul_le_mul_of_nonneg_right (le_abs_self C) h0
    _ ≤ |C| * (A k * b₁ k z) := mul_le_mul_of_nonneg_left hbz (abs_nonneg C)
    _ = _ := by ring

namespace Fam

theorem mono (h : Fam m b K u) {m' : ℕ∞} (hm : m' ≤ m) (hK : K' ⊆ K) {A : ℕ → ℝ}
    (hb : ∀ k : ℕ, (k : ℕ∞) ≤ m' → ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ b k z ∧ b k z ≤ A k * b₁ k z) :
    Fam m' b₁ K' u :=
  ⟨h.smooth.mono fun _ hz x hx => hz x (hK hx), h.bound.mono hm hK hb⟩

theorem subset (h : Fam m b K u) (hK : K' ⊆ K) : Fam m b K' u :=
  ⟨h.smooth.mono fun _ hz x hx => hz x (hK hx), fun k hk =>
    (h.bound k hk).imp fun _ hC => hC.mono fun _ hz x hx => hz x (hK hx)⟩

theorem congr (h : Fam m b K u) (he : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ K, v z =ᶠ[𝓝 x] u z) :
    Fam m b K v := by
  refine ⟨?_, fun k hk => (h.bound k hk).imp fun C hC => ?_⟩
  · filter_upwards [h.smooth, he] with z h1 h2 x hx using (h1 x hx).congr_of_eventuallyEq (h2 x hx)
  · filter_upwards [hC, he] with z h1 h2 x hx
    rw [((h2 x hx).iteratedFDeriv ℝ k).eq_of_nhds]
    exact h1 x hx

theorem add (hu : Fam m b K u) (hv : Fam m b K v) : Fam m b K fun z x => u z x + v z x := by
  refine ⟨?_, fun k hk => ?_⟩
  · filter_upwards [hu.smooth, hv.smooth] with z h1 h2 x hx using (h1 x hx).add (h2 x hx)
  · obtain ⟨C, hC⟩ := hu.bound k hk
    obtain ⟨D, hD⟩ := hv.bound k hk
    refine ⟨C + D, ?_⟩
    filter_upwards [hu.smooth, hv.smooth, hC, hD] with z h1 h2 h3 h4 x hx
    have h5 : iteratedFDeriv ℝ k (fun x => u z x + v z x) x =
        iteratedFDeriv ℝ k (u z) x + iteratedFDeriv ℝ k (v z) x :=
      iteratedFDeriv_add_apply ((h1 x hx).of_le (by exact_mod_cast le_top))
        ((h2 x hx).of_le (by exact_mod_cast le_top))
    rw [h5, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h3 x hx) (h4 x hx))

/-- Multiplication by a factor that depends on the parameter. -/
theorem smul (hu : Fam m b K u) (c : ℝ → ℝ) :
    Fam m (fun k z => |c z| * b k z) K fun z x => c z • u z x := by
  refine ⟨?_, fun k hk => (hu.bound k hk).imp fun C hC => ?_⟩
  · filter_upwards [hu.smooth] with z h1 x hx using (h1 x hx).const_smul (c z)
  · filter_upwards [hu.smooth, hC] with z h1 h3 x hx
    have h5 : iteratedFDeriv ℝ k (fun x => c z • u z x) x = c z • iteratedFDeriv ℝ k (u z) x :=
      iteratedFDeriv_const_smul_apply ((h1 x hx).of_le (by exact_mod_cast le_top))
    rw [h5, norm_smul, Real.norm_eq_abs]
    calc _ ≤ |c z| * (C * b k z) := mul_le_mul_of_nonneg_left (h3 x hx) (abs_nonneg _)
      _ = _ := by ring

theorem neg (hu : Fam m b K u) : Fam m b K fun z x => -u z x := by
  have h := hu.smul fun _ => -1
  simpa using h

theorem sub (hu : Fam m b K u) (hv : Fam m b K v) : Fam m b K fun z x => u z x - v z x := by
  simpa [sub_eq_add_neg] using hu.add hv.neg

theorem zero (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ b k z) : Fam m b K fun _ _ => (0 : X) := by
  refine ⟨.of_forall fun _ _ _ => contDiffAt_const, fun k _ => ⟨1, ?_⟩⟩
  filter_upwards [hb] with z hz x _
  have h1 : iteratedFDeriv ℝ k (fun _ : V => (0 : X)) x = 0 := by
    rw [iteratedFDeriv_fun_zero]; rfl
  rw [h1, norm_zero, one_mul]
  exact hz k

theorem sum {ι : Type*} {s : Finset ι} {w : ι → ℝ → V → X} (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ b k z)
    (h : ∀ i ∈ s, Fam m b K (w i)) : Fam m b K fun z x => ∑ i ∈ s, w i z x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero hb
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- Leibniz' rule for the weights. -/
theorem bilinear (B : X →L[ℝ] Y →L[ℝ] Z) {w : ℝ → V → Y} (hu : Fam m b₁ K u) (hw : Fam m b₂ K w)
    (h1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ b₁ k z) (h2 : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ k, 0 ≤ b₂ k z)
    (hb : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ i j, b₁ i z * b₂ j z ≤ b (i + j) z) :
    Fam m b K fun z x => B (u z x) (w z x) := by
  refine ⟨?_, fun k hk => ?_⟩
  · filter_upwards [hu.smooth, hw.smooth] with z h3 h4 x hx
    exact (B.contDiff.contDiffAt.comp x (h3 x hx)).clm_apply (h4 x hx)
  · obtain ⟨C, hC0, hC⟩ := hu.bound.uniform h1 hk
    obtain ⟨D, hD0, hD⟩ := hw.bound.uniform h2 hk
    refine ⟨‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C * D), ?_⟩
    filter_upwards [hu.smooth, hw.smooth, hC, hD, h1, h2, hb] with z h3 h4 h5 h6 h7 h8 h9 x hx
    refine (norm_iteratedFDeriv_bilinear_le_at B (h3 x hx) (h4 x hx) k).trans ?_
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (norm_nonneg B)
    have hi' := Finset.mem_range_succ_iff.1 hi
    have h10 := h9 i (k - i)
    rw [Nat.add_sub_cancel' hi'] at h10
    calc _ ≤ (k.choose i : ℝ) * (C * b₁ i z) * (D * b₂ (k - i) z) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h5 i hi' x hx) (by positivity))
            (h6 _ (Nat.sub_le _ _) x hx) (norm_nonneg _)
            (mul_nonneg (by positivity) (mul_nonneg hC0 (h7 i)))
      _ = (k.choose i : ℝ) * (C * D) * (b₁ i z * b₂ (k - i) z) := by ring
      _ ≤ (k.choose i : ℝ) * (C * D) * b k z := mul_le_mul_of_nonneg_left h10 (by positivity)

/-- A continuous linear map keeps the weights. -/
theorem clm (L : X →L[ℝ] Y) (hu : Fam m b K u) : Fam m b K fun z x => L (u z x) := by
  refine ⟨?_, fun k hk => ?_⟩
  · filter_upwards [hu.smooth] with z h1 x hx using L.contDiff.contDiffAt.comp x (h1 x hx)
  · obtain ⟨C, hC⟩ := hu.bound k hk
    refine ⟨‖L‖ * C, ?_⟩
    filter_upwards [hu.smooth, hC] with z h1 h2 x hx
    calc _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ k (u z) x‖ :=
          L.norm_iteratedFDeriv_comp_left (h1 x hx) (by exact_mod_cast le_top)
      _ ≤ ‖L‖ * (C * b k z) := mul_le_mul_of_nonneg_left (h2 x hx) (norm_nonneg _)
      _ = _ := by ring

/-- The derivative has the shifted weights. -/
theorem fderiv (hu : Fam ⊤ b K u) : Fam ⊤ (fun k => b (k + 1)) K fun z => fderiv ℝ (u z) := by
  refine ⟨?_, fun k _ => (hu.bound (k + 1) le_top).imp fun C hC => ?_⟩
  · filter_upwards [hu.smooth] with z h1 x hx using (h1 x hx).fderiv_right (by simp)
  · filter_upwards [hC] with z h1 x hx
    rw [norm_iteratedFDeriv_fderiv]
    exact h1 x hx

/-- The composition with a family of maps whose derivatives of order `i ≥ 1` are `O(rⁱ)`. -/
theorem comp {S : Set V'} {ψ : ℝ → V' → V} {r : ℝ → ℝ} (hu : Fam m b K u) (hb : Mono b)
    (hr : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 ≤ r z)
    (hψ : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ S, ContDiffAt ℝ ∞ (ψ z) x ∧ ψ z x ∈ K)
    (hD : ∀ i : ℕ, 1 ≤ i → (i : ℕ∞) ≤ m → ∃ C, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ S,
      ‖iteratedFDeriv ℝ i (ψ z) x‖ ≤ C * r z ^ i) :
    Fam m (fun k z => b k z * r z ^ k) S fun z x => u z (ψ z x) := by
  refine ⟨?_, fun k hk => ?_⟩
  · filter_upwards [hu.smooth, hψ] with z h1 h2 x hx
    exact (h1 _ (h2 x hx).2).comp x (h2 x hx).1
  · obtain ⟨C, hC0, hC⟩ := hu.bound.uniform (hb.mono fun z hz => hz.1) hk
    have h1 : ∀ i ∈ Finset.Icc 1 k, ∃ D, ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ x ∈ S,
        ‖iteratedFDeriv ℝ i (ψ z) x‖ ≤ D * r z ^ i := fun i hi =>
      hD i (Finset.mem_Icc.1 hi).1 ((Nat.cast_le.2 (Finset.mem_Icc.1 hi).2).trans hk)
    choose! D hD' using h1
    set D₀ : ℝ := 1 + ∑ i ∈ Finset.Icc 1 k, |D i| with hD₀
    have hD1 : 1 ≤ D₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    refine ⟨k ! * C * D₀ ^ k, ?_⟩
    filter_upwards [hu.smooth, hψ, hC, (Finset.eventually_all _).2 hD', hb, hr]
      with z h2 h3 h4 h5 h6 h7 x hx
    have h8 := norm_iteratedFDeriv_comp_le_at (g := u z) (f := ψ z) (x := x) (n := k)
      (h2 _ (h3 x hx).2) (h3 x hx).1 (C := C * b k z) (D := D₀ * r z)
      (fun i hi => (h4 i hi _ (h3 x hx).2).trans (mul_le_mul_of_nonneg_left (h6.2 i k hi) hC0))
      (fun i h1i hi => by
        have hi' : i ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨h1i, hi⟩
        refine (h5 i hi' x hx).trans ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h7 i)
        have h9 : |D i| ≤ D₀ := (Finset.single_le_sum (f := fun i => |D i|)
          (fun _ _ => abs_nonneg _) hi').trans (le_add_of_nonneg_left zero_le_one)
        exact ((le_abs_self _).trans h9).trans (le_self_pow₀ hD1 (by omega)))
    refine h8.trans (le_of_eq ?_)
    rw [mul_pow]
    ring

end Fam

/-- A fixed function that is smooth on a compact set has bounded derivatives there. -/
theorem fam_const {f : V → X} (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    Fam m one K fun _ => f := by
  refine ⟨.of_forall fun _ => hf, fun k _ => ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ k f) fun x hx =>
    (continuousAt_iteratedFDeriv (hf x hx) k).continuousWithinAt
  exact ⟨C, .of_forall fun z x hx => by simpa [one] using hC x hx⟩

/-- Composition with a fixed smooth map of a compact set. -/
theorem Fam.comp_const [ProperSpace V'] {S : Set V'} {ψ : V' → V} (hu : Fam m b K u) (hb : Mono b)
    (hS : IsCompact S) (hψ : ∀ x ∈ S, ContDiffAt ℝ ∞ ψ x ∧ ψ x ∈ K) :
    Fam m b S fun z x => u z (ψ x) := by
  have h1 := (fam_const (m := m) hS fun x hx => (hψ x hx).1).bound
  have h2 := hu.comp (r := fun _ => 1) hb (.of_forall fun _ => zero_le_one)
    (.of_forall fun _ => hψ) fun i _ him => (h1 i him).imp fun C hC => by simpa [one] using hC
  simpa using h2

end SurfaceEmbedding.RealizationCq
