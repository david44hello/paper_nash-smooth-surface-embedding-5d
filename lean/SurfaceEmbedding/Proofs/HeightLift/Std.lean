-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.Param
public import SurfaceEmbedding.Proofs.HeightLift.Winding

@[expose] public section

/-!
# Standard unlinks

A standard map sends the circles of a regular level to unit circles around one axis, in planes at
different integer positions on the axis. Two standard maps of one level are always isotopic.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

/-- The unit circles around the first axis at integer positions. -/
def OnCirc (v : ℝ × ℝ × ℝ) : Prop := (∃ n : ℤ, v.1 = n) ∧ v.2.1 ^ 2 + v.2.2 ^ 2 = 1

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M]

/-- A standard map on `K`. -/
structure Std (h : M → ℝ) (K : Set M) (Y : M → ℝ × ℝ × ℝ) : Prop where
  nice : ∀ p ∈ K, Nice h (fun _ => Y) 0 p
  inj : InjOn Y K
  circ : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, OnCirc (Y q)

theorem turns_int {g : ℝ → ℝ} {T c : ℝ} (h : ∀ x, g (x + T) = g x + c) (k : ℤ) (x : ℝ) :
    g (x + k * T) = g x + k * c := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 := h (x + n * T)
    push_cast at ih ⊢
    rw [show x + (n + 1) * T = x + n * T + T by ring, h1, ih]
    ring
  | pred n ih =>
    have h1 := h (x + (-n - 1) * T)
    push_cast at ih ⊢
    rw [show x + (-n - 1) * T + T = x + -n * T by ring, ih] at h1
    linarith

theorem hasDerivAt_triple {a b c : ℝ → ℝ} {a' b' c' x : ℝ} (ha : HasDerivAt a a' x)
    (hb : HasDerivAt b b' x) (hc : HasDerivAt c c' x) :
    HasDerivAt (fun x => (a x, b x, c x)) (a', b', c') x := ha.prodMk (hb.prodMk hc)

theorem triple_ne {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : (a, b, c) ≠ (0 : ℝ × ℝ × ℝ) := by
  intro h0
  have h1 : a = 0 := congrArg (fun v : ℝ × ℝ × ℝ => v.1) h0
  have h2 : b = 0 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) h0
  have h3 : c = 0 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) h0
  rcases h with h | h | h <;> contradiction

theorem sin_or_cos_ne (x : ℝ) : Real.sin x ≠ 0 ∨ Real.cos x ≠ 0 := by
  by_contra h
  push Not at h
  have := Real.sin_sq_add_cos_sq x
  rw [h.1, h.2] at this
  norm_num at this

section Angles

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] {h : M → ℝ} {K : Set M} {t : ℝ} {ι : Type u}
  {δ : ι → ℝ → M} {T : ι → ℝ} {Y : M → ℝ × ℝ × ℝ}

omit [T2Space M] in
theorem Std.angles (hY : Std h K Y) (P : Param K ι δ T) (hK : RegCurve h K t) :
    ∃ (n : ι → ℤ) (g : ι → ℝ → ℝ) (s : ι → ℝ), (∀ i, ContDiff ℝ ∞ (g i)) ∧
      (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ i x, 0 < s i * deriv (g i) x) ∧
      (∀ i (k : ℤ) x, g i (x + k * T i) = g i x + k * (s i * (2 * Real.pi))) ∧
      (∀ i x, Y (δ i x) = ((n i : ℝ), Real.cos (g i x), Real.sin (g i x))) ∧ Function.Injective n := by
  have hYs : ∀ i, ContDiff ℝ ∞ fun x => Y (δ i x) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro x
    have h1 := (hY.nice _ (P.mem i x)).1.of_const.self_of_nhds
    exact (ContMDiffAt.comp x (g := Y) (f := δ i) h1 (P.smooth i x)).contDiffAt
  have hcirc : ∀ i x, OnCirc (Y (δ i x)) := fun i x => (hY.circ _ (P.mem i x)).self_of_nhds
  have hone : ∀ i, ∃ (n : ℤ) (g : ℝ → ℝ) (s : ℝ), ContDiff ℝ ∞ g ∧ (s = 1 ∨ s = -1) ∧
      (∀ x, 0 < s * deriv g x) ∧ (∀ (k : ℤ) x, g (x + k * T i) = g x + k * (s * (2 * Real.pi))) ∧
      ∀ x, Y (δ i x) = ((n : ℝ), Real.cos (g x), Real.sin (g x)) := by
    intro i
    obtain ⟨n, hn⟩ := (hcirc i 0).1
    have hn' : ∀ x, (Y (δ i x)).1 = n := fun x => by
      rw [← hn]
      exact const_of_int (f := fun x => (Y (δ i x)).1) (hYs i).fst.continuous
        (fun x => (hcirc i x).1) x 0
    obtain ⟨g, hg, hcs⟩ := exists_angle (hYs i).snd.fst (hYs i).snd.snd fun x => (hcirc i x).2
    have hval : ∀ x, Y (δ i x) = ((n : ℝ), Real.cos (g x), Real.sin (g x)) := fun x =>
      Prod.ext (hn' x) (Prod.ext (hcs x).1 (hcs x).2)
    have hg0 : ∀ x, deriv g x ≠ 0 := by
      intro x h0
      have h1 := P.deriv_ne hK (F := fun _ => Y) (hY.nice _ (P.mem i x))
      apply h1
      simp only [hval]
      have h2 : HasDerivAt g 0 x := h0 ▸ (hg.differentiable (by simp) x).hasDerivAt
      have h3 := hasDerivAt_triple (hasDerivAt_const x (n : ℝ)) h2.cos h2.sin
      rw [h3.deriv]
      simp
    have hper : ∀ x, ∃ k : ℤ, g (x + T i) = g x + k * (2 * Real.pi) := by
      intro x
      have h1 : δ i (x + T i) = δ i x := by simpa using P.periodic i 1 x
      have h2 : Y (δ i (x + T i)) = Y (δ i x) := by rw [h1]
      rw [hval, hval] at h2
      exact exists_int_of_angle (congrArg (fun v => v.2.1) h2).symm (congrArg (fun v => v.2.2) h2).symm
    have hinj : ∀ x ∈ Ioo 0 (T i), ∀ k : ℤ, g x ≠ g 0 + k * (2 * Real.pi) := by
      intro x hx k hk
      have h1 : Y (δ i x) = Y (δ i 0) := by
        rw [hval, hval, hk, (cos_sin_add_int _ k).1, (cos_sin_add_int _ k).2]
      obtain ⟨-, m, hm⟩ := P.inj i i 0 x (hY.inj (P.mem i x) (P.mem i 0) h1).symm
      rw [zero_add] at hm
      have hT := P.pos i
      rw [hm] at hx
      have h2 : (0 : ℝ) < m := by
        by_contra h3
        nlinarith [hx.1, not_lt.mp h3]
      have h3 : (m : ℝ) < 1 := by
        by_contra h4
        nlinarith [hx.2, not_lt.mp h4]
      have h4 : 0 < m := by exact_mod_cast h2
      have h5 : m < 1 := by exact_mod_cast h3
      omega
    obtain ⟨s, hs, hsd, hsT⟩ := angle_turns hg hg0 (P.pos i) hper hinj
    exact ⟨n, g, s, hg, hs, hsd, turns_int hsT, hval⟩
  choose n g s h1 h2 h3 h4 h5 using hone
  refine ⟨n, g, s, h1, h2, h3, h4, h5, fun i j hij => ?_⟩
  obtain ⟨x, hx⟩ := angle_surj (h1 i).continuous (h2 i) (h4 i) (g j 0)
  have h6 : Y (δ i x) = Y (δ j 0) := by rw [h5, h5, hij, hx]
  exact (P.inj i j x 0 (hY.inj (P.mem i x) (P.mem j 0) h6)).1

end Angles

section Unique

variable [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] {h : M → ℝ}
  (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) {K : Set M} {t : ℝ} {ι : Type u}
  {δ : ι → ℝ → M} {T : ι → ℝ} {X Y : M → ℝ × ℝ × ℝ}

/-- The uniform angle of the parametrization with period `T`. -/
noncomputable def ang (T x : ℝ) : ℝ := 2 * Real.pi / T * x

theorem contDiff_ang (T : ℝ) : ContDiff ℝ ∞ (ang T) := contDiff_const.mul contDiff_id

theorem hasDerivAt_ang (T x : ℝ) : HasDerivAt (ang T) (2 * Real.pi / T) x := by
  have h1 := (hasDerivAt_id x).const_mul (2 * Real.pi / T)
  rw [mul_one] at h1
  exact h1

theorem ang_add {T : ℝ} (hT : 0 < T) (k : ℤ) (x : ℝ) :
    ang T (x + k * T) = ang T x + k * (2 * Real.pi) := by
  simp only [ang]
  field_simp

theorem ang_inj {T : ℝ} (hT : 0 < T) {x y : ℝ} (hc : Real.cos (ang T x) = Real.cos (ang T y))
    (hs : Real.sin (ang T x) = Real.sin (ang T y)) : ∃ k : ℤ, y = x + k * T := by
  refine angle_inj (G := ang T) (s := 1) (Or.inl rfl) ?_ (fun k x => by rw [ang_add hT, one_mul]) hc hs
  intro a b hab
  simp only [ang, one_mul]
  have : 0 < 2 * Real.pi / T := by positivity
  nlinarith

include hh

/-- Moving the circles by functions that keep them apart. -/
theorem isoOn_move (P : Param K ι δ T) (hK : RegCurve h K t)
    (hX : ∀ p ∈ K, SmF (fun _ => X) 0 p) (hY : ∀ p ∈ K, SmF (fun _ => Y) 0 p)
    {a b : ι → ℝ → ℝ} (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hab : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i j, a i τ = a j τ → |b i τ - b j τ| ≤ 2 → i = j)
    (h0 : ∀ i x, X (δ i x) = (a i 0, Real.cos (ang (T i) x) + b i 0, Real.sin (ang (T i) x)))
    (h1 : ∀ i x, Y (δ i x) = (a i 1, Real.cos (ang (T i) x) + b i 1, Real.sin (ang (T i) x))) :
    IsoOn h K X Y := by
  refine P.isoOn hh hK hX hY (f := fun i τ x =>
    (a i τ, Real.cos (ang (T i) x) + b i τ, Real.sin (ang (T i) x))) ?_ ?_ ?_ ?_ h0 h1
  · intro i
    have h2 := contDiff_ang (T i)
    have h3 := ha i
    have h4 := hb i
    fun_prop
  · intro i τ k x
    simp only [ang_add (P.pos i), (cos_sin_add_int _ k).1, (cos_sin_add_int _ k).2]
  · intro i τ _ x
    have h2 := hasDerivAt_ang (T i) x
    have h3 := hasDerivAt_triple (hasDerivAt_const x (a i τ)) (h2.cos.add_const (b i τ)) h2.sin
    rw [h3.deriv]
    have hT := P.pos i
    have h4 : 2 * Real.pi / T i ≠ 0 := by positivity
    refine triple_ne (Or.inr ?_)
    rcases sin_or_cos_ne (ang (T i) x) with h5 | h5
    · exact Or.inl (mul_ne_zero (neg_ne_zero.mpr h5) h4)
    · exact Or.inr (mul_ne_zero h5 h4)
  · intro τ hτ i j x y hxy
    have e1 : a i τ = a j τ := congrArg (fun v => v.1) hxy
    have e2 : Real.cos (ang (T i) x) + b i τ = Real.cos (ang (T j) y) + b j τ :=
      congrArg (fun v => v.2.1) hxy
    have e3 : Real.sin (ang (T i) x) = Real.sin (ang (T j) y) := congrArg (fun v => v.2.2) hxy
    have hij : i = j := by
      refine hab τ hτ i j e1 ?_
      rw [show b i τ - b j τ = Real.cos (ang (T j) y) - Real.cos (ang (T i) x) by linarith, abs_le]
      constructor <;>
        linarith [Real.neg_one_le_cos (ang (T i) x), Real.cos_le_one (ang (T i) x),
          Real.neg_one_le_cos (ang (T j) y), Real.cos_le_one (ang (T j) y)]
    subst hij
    exact ⟨rfl, ang_inj (P.pos i) (by linarith) e3⟩

/-- Every standard map is joined to the map with the given positions and uniform angles. -/
theorem Std.toCanon (hY : Std h K Y) (P : Param K ι δ T) (hK : RegCurve h K t)
    {m : ι → ℤ} (hm : Function.Injective m) (hX : ∀ p ∈ K, SmF (fun _ => X) 0 p)
    (hXv : ∀ i x, X (δ i x) = ((m i : ℝ), Real.cos (ang (T i) x), Real.sin (ang (T i) x))) :
    IsoOn h K Y X := by
  obtain ⟨n, g, s, g1, g2, g3, g4, g5, hn⟩ := hY.angles P hK
  have hc : IsClosed K := hK.compact.isClosed
  have hss : ∀ i, s i * s i = 1 := fun i => by rcases g2 i with h | h <;> rw [h] <;> norm_num
  have hang : ∀ i, ContDiff ℝ ∞ (ang (T i)) := fun i => contDiff_ang _
  have hint : ∀ {i j : ι}, |(n i : ℝ) - n j| < 1 → i = j := by
    intro i j hij
    refine hn ?_
    have h1 : |n i - n j| < 1 := by exact_mod_cast hij
    have := Int.abs_lt_one_iff.mp h1
    omega
  have hsint : ∀ i (k : ℤ), ∃ l : ℤ, (k : ℝ) * (s i * (2 * Real.pi)) = l * (2 * Real.pi) := by
    intro i k
    rcases g2 i with h | h
    · exact ⟨k, by rw [h]; ring⟩
    · exact ⟨-k, by rw [h]; push_cast; ring⟩
  -- the intermediate maps
  obtain ⟨A, hA, hAv⟩ := P.exists_map hc
    (f := fun i x => ((n i : ℝ), Real.cos (s i * ang (T i) x), Real.sin (s i * ang (T i) x)))
    (fun i => by have := hang i; fun_prop) (fun i k x => by
      obtain ⟨l, hl⟩ := hsint i k
      rw [ang_add (P.pos i), show s i * (ang (T i) x + k * (2 * Real.pi)) =
        s i * ang (T i) x + l * (2 * Real.pi) by rw [← hl]; ring]
      simp only [(cos_sin_add_int _ l).1, (cos_sin_add_int _ l).2])
  obtain ⟨B, hB, hBv⟩ := P.exists_map hc
    (f := fun i x => ((n i : ℝ), Real.cos (ang (T i) x), Real.sin (ang (T i) x)))
    (fun i => by have := hang i; fun_prop) (fun i k x => by
      simp only [ang_add (P.pos i), (cos_sin_add_int _ k).1, (cos_sin_add_int _ k).2])
  obtain ⟨C, hC, hCv⟩ := P.exists_map hc
    (f := fun i x => ((n i : ℝ), Real.cos (ang (T i) x) + 3 * n i, Real.sin (ang (T i) x)))
    (fun i => by have := hang i; fun_prop) (fun i k x => by
      simp only [ang_add (P.pos i), (cos_sin_add_int _ k).1, (cos_sin_add_int _ k).2])
  obtain ⟨D, hD, hDv⟩ := P.exists_map hc
    (f := fun i x => ((m i : ℝ), Real.cos (ang (T i) x) + 3 * n i, Real.sin (ang (T i) x)))
    (fun i => by have := hang i; fun_prop) (fun i k x => by
      simp only [ang_add (P.pos i), (cos_sin_add_int _ k).1, (cos_sin_add_int _ k).2])
  -- first the angles
  have s1 : IsoOn h K Y A := by
    refine P.isoOn hh hK (fun p hp => (hY.nice p hp).1) (fun p _ => hA p)
      (f := fun i τ x => ((n i : ℝ), Real.cos ((1 - τ) * g i x + τ * (s i * ang (T i) x)),
        Real.sin ((1 - τ) * g i x + τ * (s i * ang (T i) x)))) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      have := hang i
      have := g1 i
      fun_prop
    · intro i τ k x
      obtain ⟨l, hl⟩ := hsint i k
      rw [ang_add (P.pos i), g4, show (1 - τ) * (g i x + k * (s i * (2 * Real.pi))) +
        τ * (s i * (ang (T i) x + k * (2 * Real.pi))) =
        ((1 - τ) * g i x + τ * (s i * ang (T i) x)) + l * (2 * Real.pi) by rw [← hl]; ring]
      simp only [(cos_sin_add_int _ l).1, (cos_sin_add_int _ l).2]
    · intro i τ hτ x
      have h1 : HasDerivAt (fun x => (1 - τ) * g i x + τ * (s i * ang (T i) x))
          ((1 - τ) * deriv (g i) x + τ * (s i * (2 * Real.pi / T i))) x :=
        (((g1 i).differentiable (by simp) x).hasDerivAt.const_mul _).add
          (((hasDerivAt_ang (T i) x).const_mul _).const_mul _)
      have h2 := hasDerivAt_triple (hasDerivAt_const x (n i : ℝ)) h1.cos h1.sin
      rw [h2.deriv]
      have hT := P.pos i
      have h3 : 0 < s i * ((1 - τ) * deriv (g i) x + τ * (s i * (2 * Real.pi / T i))) := by
        have e : s i * ((1 - τ) * deriv (g i) x + τ * (s i * (2 * Real.pi / T i))) =
            (1 - τ) * (s i * deriv (g i) x) + τ * (2 * Real.pi / T i) := by
          linear_combination (τ * (2 * Real.pi / T i)) * hss i
        rw [e]
        have h4 := g3 i x
        have h5 : 0 < 2 * Real.pi / T i := by positivity
        rcases hτ.1.eq_or_lt with h6 | h6
        · rw [← h6]; linarith
        · have := mul_pos h6 h5
          have := mul_nonneg (sub_nonneg.mpr hτ.2) h4.le
          linarith
      have h4 : (1 - τ) * deriv (g i) x + τ * (s i * (2 * Real.pi / T i)) ≠ 0 := by
        intro h5
        rw [h5, mul_zero] at h3
        exact lt_irrefl _ h3
      refine triple_ne (Or.inr ?_)
      rcases sin_or_cos_ne ((1 - τ) * g i x + τ * (s i * ang (T i) x)) with h5 | h5
      · exact Or.inl (mul_ne_zero (neg_ne_zero.mpr h5) h4)
      · exact Or.inr (mul_ne_zero h5 h4)
    · intro τ hτ i j x y hxy
      have e1 : (n i : ℝ) = n j := congrArg (fun v => v.1) hxy
      have hij : i = j := hn (by exact_mod_cast e1)
      subst hij
      refine ⟨rfl, angle_inj (G := fun x => (1 - τ) * g i x + τ * (s i * ang (T i) x)) (g2 i) ?_ ?_
        (congrArg (fun v => v.2.1) hxy) (congrArg (fun v => v.2.2) hxy)⟩
      · have hT := P.pos i
        have m1 : StrictMono fun x => s i * g i x := by
          refine strictMono_of_deriv_pos fun x => ?_
          rw [deriv_const_mul _ ((g1 i).differentiable (by simp) x)]
          exact g3 i x
        have m2 : StrictMono (ang (T i)) := by
          intro a b hab
          simp only [ang]
          have : 0 < 2 * Real.pi / T i := by positivity
          nlinarith
        intro a b hab
        have h1 := m1 hab
        have h2 := m2 hab
        have e : ∀ x, s i * ((1 - τ) * g i x + τ * (s i * ang (T i) x)) =
            (1 - τ) * (s i * g i x) + τ * ang (T i) x := fun x => by
          linear_combination (τ * ang (T i) x) * hss i
        simp only at h1 ⊢
        rw [e, e]
        rcases hτ.1.eq_or_lt with h6 | h6
        · rw [← h6]; linarith
        · have := mul_lt_mul_of_pos_left h2 h6
          have := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hτ.2)
          linarith
      · intro k x
        simp only [ang_add (P.pos i), g4]
        ring
    · intro i x
      rw [g5]; simp
    · intro i x
      rw [hAv]; simp
  -- then the orientations
  have s2 : IsoOn h K A B := by
    refine P.isoOn hh hK (fun p _ => hA p) (fun p _ => hB p)
      (f := fun i τ x => ((n i : ℝ) + τ * (1 - τ) * Real.sin (ang (T i) x), Real.cos (ang (T i) x),
        ((1 - τ) * s i + τ) * Real.sin (ang (T i) x))) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      have := hang i
      fun_prop
    · intro i τ k x
      simp only [ang_add (P.pos i), (cos_sin_add_int _ k).1, (cos_sin_add_int _ k).2]
    · intro i τ hτ x
      have h1 := hasDerivAt_ang (T i) x
      have h2 := hasDerivAt_triple ((h1.sin.const_mul (τ * (1 - τ))).const_add (n i : ℝ)) h1.cos
        (h1.sin.const_mul ((1 - τ) * s i + τ))
      rw [h2.deriv]
      have hT := P.pos i
      have h4 : 2 * Real.pi / T i ≠ 0 := by positivity
      refine triple_ne ?_
      rcases sin_or_cos_ne (ang (T i) x) with h5 | h5
      · exact Or.inr (Or.inl (mul_ne_zero (neg_ne_zero.mpr h5) h4))
      · by_cases h6 : (1 - τ) * s i + τ = 0
        · refine Or.inl (mul_ne_zero ?_ (mul_ne_zero h5 h4))
          intro h7
          rcases mul_eq_zero.mp h7 with h8 | h8
          · rw [h8] at h6
            rcases g2 i with h | h <;> rw [h] at h6 <;> norm_num at h6
          · rw [h8] at h6
            have : τ = 1 := by linarith
            rw [this] at h6
            norm_num at h6
        · exact Or.inr (Or.inr (mul_ne_zero h6 (mul_ne_zero h5 h4)))
    · intro τ hτ i j x y hxy
      have e1 : (n i : ℝ) + τ * (1 - τ) * Real.sin (ang (T i) x) =
        n j + τ * (1 - τ) * Real.sin (ang (T j) y) := congrArg (fun v => v.1) hxy
      have e2 : Real.cos (ang (T i) x) = Real.cos (ang (T j) y) := congrArg (fun v => v.2.1) hxy
      have e3 : ((1 - τ) * s i + τ) * Real.sin (ang (T i) x) =
        ((1 - τ) * s j + τ) * Real.sin (ang (T j) y) := congrArg (fun v => v.2.2) hxy
      have hτ1 : 0 ≤ τ * (1 - τ) := mul_nonneg hτ.1 (sub_nonneg.mpr hτ.2)
      have hτ2 : τ * (1 - τ) ≤ 1 / 4 := by nlinarith [sq_nonneg (τ - 1 / 2)]
      have hij : i = j := by
        refine hint ?_
        have h1 : (n i : ℝ) - n j =
            τ * (1 - τ) * (Real.sin (ang (T j) y) - Real.sin (ang (T i) x)) := by linarith
        have h2 : |Real.sin (ang (T j) y) - Real.sin (ang (T i) x)| ≤ 2 := by
          rw [abs_le]
          constructor <;> linarith [Real.neg_one_le_sin (ang (T i) x), Real.sin_le_one (ang (T i) x),
            Real.neg_one_le_sin (ang (T j) y), Real.sin_le_one (ang (T j) y)]
        rw [h1, abs_mul, abs_of_nonneg hτ1]
        nlinarith [abs_nonneg (Real.sin (ang (T j) y) - Real.sin (ang (T i) x))]
      subst hij
      refine ⟨rfl, ang_inj (P.pos i) e2 ?_⟩
      by_cases h6 : (1 - τ) * s i + τ = 0
      · have h7 : τ * (1 - τ) ≠ 0 := by
          intro h7
          rcases mul_eq_zero.mp h7 with h8 | h8
          · rw [h8] at h6
            rcases g2 i with h | h <;> rw [h] at h6 <;> norm_num at h6
          · rw [h8] at h6
            have : τ = 1 := by linarith
            rw [this] at h6
            norm_num at h6
        exact mul_left_cancel₀ h7 (by linarith)
      · exact mul_left_cancel₀ h6 e3
    · intro i x
      rw [hAv]
      rcases g2 i with h | h <;> simp [h]
    · intro i x
      rw [hBv]; simp
  -- then the positions
  have s3 : IsoOn h K B C := by
    refine isoOn_move hh P hK (fun p _ => hB p) (fun p _ => hC p) (a := fun i _ => n i)
      (b := fun i τ => 3 * n i * τ) (fun i => contDiff_const) (fun i => by fun_prop) ?_ ?_ ?_
    · intro τ _ i j e _
      exact hn (by exact_mod_cast e)
    · intro i x; rw [hBv]; simp
    · intro i x; rw [hCv]; simp
  have s4 : IsoOn h K C D := by
    refine isoOn_move hh P hK (fun p _ => hC p) (fun p _ => hD p)
      (a := fun i τ => (1 - τ) * n i + τ * m i)
      (b := fun i _ => 3 * n i) (fun i => by fun_prop) (fun i => contDiff_const) ?_ ?_ ?_
    · intro τ _ i j _ e
      refine hint ?_
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at e
      linarith
    · intro i x; rw [hCv]; simp
    · intro i x; rw [hDv]; simp
  have s5 : IsoOn h K D X := by
    refine isoOn_move hh P hK (fun p _ => hD p) hX (a := fun i _ => m i)
      (b := fun i τ => 3 * n i * (1 - τ)) (fun i => contDiff_const) (fun i => by fun_prop) ?_ ?_ ?_
    · intro τ _ i j e _
      exact hm (by exact_mod_cast e)
    · intro i x; rw [hDv]; simp
    · intro i x; rw [hXv]; simp
  exact s1.trans hh (s2.trans hh (s3.trans hh (s4.trans hh s5)))

theorem exists_canon (hK : RegCurve h K t) (N : ℤ) :
    ∃ (ι : Type u) (δ : ι → ℝ → M) (T : ι → ℝ) (m : ι → ℤ) (X : M → ℝ × ℝ × ℝ), Param K ι δ T ∧
      Function.Injective m ∧ (∀ i, N ≤ m i) ∧ (∀ p, SmF (fun _ => X) 0 p) ∧
      ∀ i x, X (δ i x) = ((m i : ℝ), Real.cos (ang (T i) x), Real.sin (ang (T i) x)) := by
  obtain ⟨ι, hι, δ, T, P⟩ := hK.exists_param hh
  obtain ⟨e, he⟩ := exists_injective_nat ι
  obtain ⟨X, hX, hXv⟩ := P.exists_map hK.compact.isClosed
    (f := fun i x => (((N + e i : ℤ) : ℝ), Real.cos (ang (T i) x), Real.sin (ang (T i) x)))
    (fun i => by have := contDiff_ang (T i); fun_prop) (fun i k x => by
      simp only [ang_add (P.pos i), (cos_sin_add_int _ k).1, (cos_sin_add_int _ k).2])
  refine ⟨ι, δ, T, fun i => N + e i, X, P, fun i j hij => he ?_, fun i => by simp, hX, hXv⟩
  have : N + (e i : ℤ) = N + e j := hij
  omega

/-- Two standard maps of a regular curve are joined. -/
theorem Std.isoOn (hK : RegCurve h K t) (hX : Std h K X) (hY : Std h K Y) : IsoOn h K X Y := by
  obtain ⟨ι, δ, T, m, Z, P, hm, -, hZ, hZv⟩ := exists_canon hh hK 0
  exact (hX.toCanon hh P hK hm (fun p _ => hZ p) hZv).trans hh
    ((hY.toCanon hh P hK hm (fun p _ => hZ p) hZv).symm hh)

/-- A regular curve has a standard map, with positions as large as we like. -/
theorem exists_std (hK : RegCurve h K t) (N : ℤ) :
    ∃ Y, Std h K Y ∧ ∀ p ∈ K, ∀ᶠ q in 𝓝 p, (N : ℝ) ≤ (Y q).1 := by
  obtain ⟨ι, δ, T, m, X, P, hm, hN, hX, hXv⟩ := exists_canon hh hK N
  set r : ℝ × ℝ × ℝ → ℝ := fun v => √(v.2.1 ^ 2 + v.2.2 ^ 2) with hr
  set Y : M → ℝ × ℝ × ℝ := fun q => ((round (X q).1 : ℝ), (X q).2.1 / r (X q), (X q).2.2 / r (X q))
    with hY
  have hYX : ∀ i x, Y (δ i x) = X (δ i x) := by
    intro i x
    simp only [hY, hr, hXv, Real.cos_sq_add_sin_sq, Real.sqrt_one, div_one, round_intCast]
  have hnear : ∀ i x, ∀ᶠ q in 𝓝 (δ i x), round (X q).1 = m i ∧ 0 < (X q).2.1 ^ 2 + (X q).2.2 ^ 2 ∧
      ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ X q := by
    intro i x
    have h1 := (hX (δ i x)).of_const
    have hc : ContinuousAt X (δ i x) := h1.self_of_nhds.continuousAt
    have c1 : ∀ᶠ q in 𝓝 (δ i x), (X q).1 ∈ Ioo ((m i : ℝ) - 1 / 4) (m i + 1 / 4) := by
      refine hc.fst.eventually_mem (Ioo_mem_nhds ?_ ?_) <;> rw [hXv] <;> simp only <;> linarith
    have c2 : ∀ᶠ q in 𝓝 (δ i x), 0 < (X q).2.1 ^ 2 + (X q).2.2 ^ 2 := by
      refine ((hc.snd.fst.pow 2).add (hc.snd.snd.pow 2)).eventually_mem (Ioi_mem_nhds ?_)
      change 0 < (X (δ i x)).2.1 ^ 2 + (X (δ i x)).2.2 ^ 2
      rw [hXv]
      simp
    filter_upwards [c1, c2, h1] with q a b d
    refine ⟨?_, b, d⟩
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> linarith [a.1, a.2]
  have hYs : ∀ i x, ∀ᶠ q in 𝓝 (δ i x), ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Y q := by
    intro i x
    filter_upwards [(hnear i x).eventually_nhds] with q hq
    obtain ⟨-, h2, h3⟩ := hq.self_of_nhds
    have h4 : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ × ℝ => ((m i : ℝ), v.2.1 / r v, v.2.2 / r v)) (X q) := by
      have h5 : ContDiffAt ℝ ∞ r (X q) :=
        ContDiffAt.sqrt (by fun_prop) h2.ne'
      have h6 : r (X q) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
      exact contDiffAt_const.prodMk ((contDiffAt_snd.fst.div h5 h6).prodMk
        (contDiffAt_snd.snd.div h5 h6))
    refine (ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) q h4.contMDiffAt h3).congr_of_eventuallyEq ?_
    filter_upwards [hq] with q' hq'
    simp only [hY, hq'.1, Function.comp_apply]
  refine ⟨Y, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨i, x, rfl⟩ := P.cover p hp
    refine P.nice hh hK (smF_const (hYs i x)) ?_
    simp only [hYX, hXv]
    have h2 := hasDerivAt_ang (T i) x
    have h3 := hasDerivAt_triple (hasDerivAt_const x (m i : ℝ)) h2.cos h2.sin
    rw [h3.deriv]
    have hT := P.pos i
    have h4 : 2 * Real.pi / T i ≠ 0 := by positivity
    refine triple_ne (Or.inr ?_)
    rcases sin_or_cos_ne (ang (T i) x) with h5 | h5
    · exact Or.inl (mul_ne_zero (neg_ne_zero.mpr h5) h4)
    · exact Or.inr (mul_ne_zero h5 h4)
  · intro p hp q hq hpq
    obtain ⟨i, x, rfl⟩ := P.cover p hp
    obtain ⟨j, y, rfl⟩ := P.cover q hq
    rw [hYX, hYX, hXv, hXv] at hpq
    have e1 : (m i : ℝ) = m j := congrArg (fun v => v.1) hpq
    have hij : i = j := hm (by exact_mod_cast e1)
    subst hij
    obtain ⟨k, rfl⟩ := ang_inj (P.pos i) (congrArg (fun v => v.2.1) hpq) (congrArg (fun v => v.2.2) hpq)
    rw [P.periodic]
  · intro p hp
    obtain ⟨i, x, rfl⟩ := P.cover p hp
    filter_upwards [hnear i x] with q hq
    refine ⟨⟨_, rfl⟩, ?_⟩
    simp only [hY, hr, div_pow, Real.sq_sqrt hq.2.1.le]
    rw [← add_div, div_self hq.2.1.ne']
  · intro p hp
    obtain ⟨i, x, rfl⟩ := P.cover p hp
    filter_upwards [hnear i x] with q hq
    simp only [hY, hq.1]
    exact_mod_cast hN i

end Unique

end SurfaceEmbedding.HeightLift
