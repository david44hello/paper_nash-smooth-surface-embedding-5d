-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# Compact one-dimensional sets are unions of circles

The one-dimensional structure of a set `K` is given by its unit speed parametrizations. Here only their
formal properties are used: two of them through the same point agree near it up to a reflection. Then
each one extends to the whole line, and on a compact `K` it is periodic and injective modulo its period.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Filter

/-- The formal properties of the germs at `0` of unit speed parametrizations of `K`. -/
structure LineSys {Y : Type*} [TopologicalSpace Y] (K : Set Y) (U : (ℝ → Y) → Prop) : Prop where
  congr : ∀ γ γ', U γ → γ =ᶠ[𝓝 0] γ' → U γ'
  shift : ∀ γ, U γ → ∀ᶠ x in 𝓝 (0 : ℝ), U (fun y => γ (x + y))
  neg : ∀ γ, U γ → U (fun y => γ (-y))
  exist : ∀ P ∈ K, ∃ γ, U γ ∧ γ 0 = P
  uniq : ∀ γ γ', U γ → U γ' → γ 0 = γ' 0 → γ' =ᶠ[𝓝 0] γ ∨ γ' =ᶠ[𝓝 0] fun y => γ (-y)
  inj : ∀ γ, U γ → ∃ r > 0, InjOn γ (Ioo (-r) r)
  cont : ∀ γ, U γ → ContinuousAt γ 0
  mem : ∀ γ, U γ → γ 0 ∈ K
  nhds : ∀ γ, U γ → 𝓝[K] (γ 0) ≤ map γ (𝓝 0)

theorem eventually_add_left {P : ℝ → Prop} (x : ℝ) :
    (∀ᶠ y in 𝓝 0, P (x + y)) ↔ ∀ᶠ z in 𝓝 x, P z := by
  rw [← map_add_left_nhds_zero x, eventually_map]

namespace LineSys

universe u

variable {Y : Type u} [TopologicalSpace Y] {K : Set Y} {U : (ℝ → Y) → Prop}

/-- `γ` is a unit speed parametrization near `x`. -/
def At (U : (ℝ → Y) → Prop) (γ : ℝ → Y) (x : ℝ) : Prop := U fun y => γ (x + y)

variable (S : LineSys K U)

include S

theorem at_congr {γ γ' : ℝ → Y} {x : ℝ} (h : At U γ x) (h' : γ =ᶠ[𝓝 x] γ') : At U γ' x :=
  S.congr _ _ h ((eventually_add_left (P := fun z => γ z = γ' z) x).mpr h')

theorem at_eventually {γ : ℝ → Y} {x : ℝ} (h : At U γ x) : ∀ᶠ z in 𝓝 x, At U γ z := by
  rw [← eventually_add_left]
  filter_upwards [S.shift _ h] with y hy
  simpa only [At, add_assoc] using hy

omit S in
theorem at_shift {γ : ℝ → Y} {c x : ℝ} : At U (fun y => γ (c + y)) x ↔ At U γ (c + x) := by
  simp only [At, add_assoc]

theorem at_neg {γ : ℝ → Y} {x : ℝ} (h : At U γ (-x)) : At U (fun y => γ (-y)) x := by
  have := S.neg _ h
  simpa only [At, neg_add] using this

theorem at_cont {γ : ℝ → Y} {x : ℝ} (h : At U γ x) : ContinuousAt γ x := by
  have h1 := S.cont _ h
  unfold ContinuousAt at h1 ⊢
  rw [← map_add_left_nhds_zero x, tendsto_map'_iff]
  simpa [Function.comp_def] using h1

theorem at_mem {γ : ℝ → Y} {x : ℝ} (h : At U γ x) : γ x ∈ K := by
  simpa using S.mem _ h

theorem at_nhds {γ : ℝ → Y} {x : ℝ} (h : At U γ x) : 𝓝[K] (γ x) ≤ map γ (𝓝 x) := by
  have h1 := S.nhds _ h
  rw [← map_add_left_nhds_zero x, map_map]
  simpa [Function.comp_def] using h1

theorem at_uniq {γ γ' : ℝ → Y} {x x' : ℝ} (h : At U γ x) (h' : At U γ' x') (he : γ x = γ' x') :
    (∀ᶠ y in 𝓝 0, γ' (x' + y) = γ (x + y)) ∨ ∀ᶠ y in 𝓝 0, γ' (x' + y) = γ (x + -y) :=
  S.uniq _ _ h h' (by simpa using he)

theorem agree [T2Space Y] {I : Set ℝ} (hI : IsPreconnected I) {γ γ' : ℝ → Y}
    (h : ∀ x ∈ I, At U γ x) (h' : ∀ x ∈ I, At U γ' x) {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (he : γ =ᶠ[𝓝 x₀] γ') : ∀ x ∈ I, γ x = γ' x := by
  set s : Set ℝ := {x | γ =ᶠ[𝓝 x] γ'} with hs
  have hso : IsOpen s := isOpen_iff_mem_nhds.mpr fun x hx => eventually_eventually_nhds.mpr hx
  have hsub : I ⊆ s := by
    refine hI.subset_of_closure_inter_subset hso ⟨x₀, hx₀, he⟩ ?_
    rintro x ⟨hxc, hxI⟩
    have hf : ∃ᶠ y in 𝓝 x, y ∈ s := mem_closure_iff_frequently.mp hxc
    have hval : γ x = γ' x := by
      refine tendsto_nhds_unique_of_frequently_eq (S.at_cont (h x hxI)) (S.at_cont (h' x hxI)) ?_
      exact hf.mono fun y hy => (hy : γ =ᶠ[𝓝 y] γ').eq_of_nhds
    rcases S.at_uniq (h x hxI) (h' x hxI) hval with h1 | h1
    · have : γ' =ᶠ[𝓝 x] γ := (eventually_add_left (P := fun z => γ' z = γ z) x).mp h1
      exact this.symm
    · obtain ⟨r, hr, hinj⟩ := S.inj _ (h x hxI)
      have h2 : ∀ᶠ z in 𝓝 x, γ' z = γ (x + -(z - x)) ∧ z - x ∈ Ioo (-r) r := by
        rw [← eventually_add_left]
        filter_upwards [h1, Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with y hy hy'
        simpa using ⟨hy, hy'⟩
      obtain ⟨z, hz, hz1, hz2⟩ := (hf.and_eventually h2).exists
      have h3 : γ z = γ' z := (hz : γ =ᶠ[𝓝 z] γ').eq_of_nhds
      have h4 : z - x = -(z - x) := by
        refine hinj hz2 ⟨by linarith [hz2.2], by linarith [hz2.1]⟩ ?_
        simp only [add_sub_cancel]
        rw [h3, hz1]
      have : z = x := by linarith
      rwa [this] at hz
  exact fun x hx => (hsub hx : γ =ᶠ[𝓝 x] γ').eq_of_nhds

theorem uniform (hK : IsCompact K) :
    ∃ r > 0, ∀ P ∈ K, ∃ γ, γ 0 = P ∧ ∀ x, |x| < r → At U γ x := by
  have key : ∃ r > 0, ∀ P ∈ K, P ∈ K → ∃ γ, γ 0 = P ∧ ∀ x, |x| < r → At U γ x := by
    refine hK.induction_on (p := fun s => ∃ r > 0, ∀ P ∈ s, P ∈ K → ∃ γ, γ 0 = P ∧
      ∀ x, |x| < r → At U γ x) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨r, hr, h⟩
      exact ⟨r, hr, fun P hP => h P (hst hP)⟩
    · rintro s t ⟨r, hr, h⟩ ⟨r', hr', h'⟩
      refine ⟨min r r', lt_min hr hr', fun P hP hPK => ?_⟩
      rcases hP with hP | hP
      · obtain ⟨γ, h0, h1⟩ := h P hP hPK
        exact ⟨γ, h0, fun x hx => h1 x (hx.trans_le (min_le_left _ _))⟩
      · obtain ⟨γ, h0, h1⟩ := h' P hP hPK
        exact ⟨γ, h0, fun x hx => h1 x (hx.trans_le (min_le_right _ _))⟩
    · intro P hP
      obtain ⟨γ, hγ, h0⟩ := S.exist P hP
      obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff.mp (S.shift γ hγ)
      refine ⟨γ '' Ioo (-(ρ / 2)) (ρ / 2), ?_, ρ / 2, by linarith, ?_⟩
      · rw [← h0]
        exact S.nhds γ hγ (image_mem_map (Ioo_mem_nhds (by linarith) (by linarith)))
      · rintro _ ⟨x, hx, rfl⟩ -
        refine ⟨fun y => γ (x + y), by simp, fun y hy => at_shift.mpr ?_⟩
        refine h1 ?_
        rw [Real.dist_eq, sub_zero]
        have : |x| < ρ / 2 := abs_lt.mpr hx
        linarith [abs_add_le x y]
  obtain ⟨r, hr, h⟩ := key
  exact ⟨r, hr, fun P hP => h P hP hP⟩

theorem extend_right [T2Space Y] {r : ℝ} (hr : 0 < r)
    (hu : ∀ P ∈ K, ∃ γ, γ 0 = P ∧ ∀ x, |x| < r → At U γ x) {a b : ℝ} (hab : a + r ≤ b)
    {γ : ℝ → Y} (hγ : ∀ x ∈ Ioo a b, At U γ x) :
    ∃ γ', (∀ x ∈ Ioo a (b + r / 2), At U γ' x) ∧ ∀ x < b, γ' x = γ x := by
  set x₀ := b - r / 2 with hx₀
  have hx₀I : x₀ ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨σ, hσ0, hσ⟩ := hu _ (S.at_mem (hγ x₀ hx₀I))
  have hσ' : ∃ σ' : ℝ → Y, (∀ x, |x| < r → At U σ' x) ∧ ∀ᶠ y in 𝓝 0, σ' (0 + y) = γ (x₀ + y) := by
    rcases S.at_uniq (hγ x₀ hx₀I) (hσ 0 (by simpa using hr)) hσ0.symm with h1 | h1
    · exact ⟨σ, hσ, h1⟩
    · refine ⟨fun y => σ (-y), fun x hx => S.at_neg (hσ (-x) (by simpa using hx)), ?_⟩
      have h2 : Tendsto (fun y : ℝ => -y) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_neg (G := ℝ)).tendsto 0
      filter_upwards [h2.eventually h1] with y hy
      simpa using hy
  obtain ⟨σ', hσ1, hσ2⟩ := hσ'
  set τ : ℝ → Y := fun x => σ' (-x₀ + x) with hτ
  have hτA : ∀ x, |-x₀ + x| < r → At U τ x := fun x hx => at_shift.mpr (hσ1 _ hx)
  have hag : ∀ x ∈ Ioo (max a (x₀ - r)) b, γ x = τ x := by
    refine S.agree isPreconnected_Ioo (fun x hx => hγ x ⟨(max_lt_iff.mp hx.1).1, hx.2⟩)
      (fun x hx => hτA x ?_) (x₀ := x₀) ⟨max_lt hx₀I.1 (by linarith), hx₀I.2⟩ ?_
    · have := (max_lt_iff.mp hx.1).2
      rw [abs_lt]; constructor <;> linarith [hx.2]
    · refine (eventually_add_left (P := fun z => γ z = τ z) x₀).mp ?_
      filter_upwards [hσ2] with y hy
      simp only [hτ, neg_add_cancel_left]
      simpa using hy.symm
  refine ⟨fun x => if x < b then γ x else τ x, fun x hx => ?_, fun x hx => if_pos hx⟩
  rcases lt_or_ge x b with h1 | h1
  · refine S.at_congr (hγ x ⟨hx.1, h1⟩) ?_
    filter_upwards [Iio_mem_nhds h1] with y hy
    rw [if_pos (show y < b from hy)]
  · refine S.at_congr (hτA x (by rw [abs_lt]; constructor <;> linarith [hx.2])) ?_
    have h2 : max a (x₀ - r) < x := max_lt hx.1 (by linarith)
    filter_upwards [Ioi_mem_nhds h2] with y hy
    by_cases h3 : y < b
    · rw [if_pos h3]; exact (hag y ⟨hy, h3⟩).symm
    · rw [if_neg h3]

theorem extend_both [T2Space Y] {r : ℝ} (hr : 0 < r)
    (hu : ∀ P ∈ K, ∃ γ, γ 0 = P ∧ ∀ x, |x| < r → At U γ x) {R : ℝ} (hR : r ≤ R)
    {γ : ℝ → Y} (hγ : ∀ x ∈ Ioo (-R) R, At U γ x) :
    ∃ γ', (∀ x ∈ Ioo (-(R + r / 2)) (R + r / 2), At U γ' x) ∧ γ' =ᶠ[𝓝 0] γ := by
  obtain ⟨γ₁, h1, h2⟩ := S.extend_right hr hu (a := -R) (b := R) (by linarith) hγ
  have h3 : ∀ x ∈ Ioo (-(R + r / 2)) R, At U (fun y => γ₁ (-y)) x := fun x hx =>
    S.at_neg (h1 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  obtain ⟨γ₂, h4, h5⟩ := S.extend_right hr hu (by linarith) h3
  refine ⟨fun y => γ₂ (-y), fun x hx => S.at_neg (h4 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩), ?_⟩
  filter_upwards [Ioo_mem_nhds (show -R < 0 by linarith) (show 0 < R by linarith)] with y hy
  rw [h5 (-y) (by linarith [hy.1]), neg_neg, h2 y hy.2]

/-- Every point of `K` lies on a unit speed line defined on all of `ℝ`. -/
theorem exists_global [T2Space Y] (hK : IsCompact K) {P : Y} (hP : P ∈ K) :
    ∃ γ : ℝ → Y, (∀ x, At U γ x) ∧ γ 0 = P := by
  obtain ⟨r, hr, hu⟩ := S.uniform hK
  obtain ⟨γ₀, h0, hγ₀⟩ := hu P hP
  have step : ∀ n : ℕ, ∃ γ, (∀ x ∈ Ioo (-(r + n * (r / 2))) (r + n * (r / 2)), At U γ x) ∧
      γ =ᶠ[𝓝 0] γ₀ := by
    intro n
    induction n with
    | zero => exact ⟨γ₀, fun x hx => hγ₀ x (abs_lt.mpr (by simpa using hx)), EventuallyEq.rfl⟩
    | succ n ih =>
      obtain ⟨γ, h1, h2⟩ := ih
      have hR : r ≤ r + n * (r / 2) := by
        have : (0 : ℝ) ≤ n * (r / 2) := by positivity
        linarith
      obtain ⟨γ', h3, h4⟩ := S.extend_both hr hu hR h1
      refine ⟨γ', fun x hx => h3 x ?_, h4.trans h2⟩
      push_cast at hx
      constructor <;> linarith [hx.1, hx.2]
  choose Γ hΓ1 hΓ2 using step
  have hag : ∀ (n m : ℕ) (x : ℝ), |x| < r + n * (r / 2) → |x| < r + m * (r / 2) → Γ n x = Γ m x := by
    intro n m x hn hm
    set R := min (r + n * (r / 2)) (r + m * (r / 2)) with hR
    have hxR : |x| < R := lt_min hn hm
    refine S.agree (I := Ioo (-R) R) isPreconnected_Ioo ?_ ?_ (x₀ := 0) ?_ ?_ x (abs_lt.mp hxR)
    · exact fun y hy => hΓ1 n y ⟨by linarith [hy.1, min_le_left (r + n * (r / 2)) (r + m * (r / 2))],
        hy.2.trans_le (min_le_left _ _)⟩
    · exact fun y hy => hΓ1 m y ⟨by linarith [hy.1, min_le_right (r + n * (r / 2)) (r + m * (r / 2))],
        hy.2.trans_le (min_le_right _ _)⟩
    · have : 0 < R := (abs_nonneg x).trans_lt hxR
      exact ⟨by linarith, this⟩
    · exact (hΓ2 n).trans (hΓ2 m).symm
  set N : ℝ → ℕ := fun x => ⌈|x| / (r / 2)⌉₊ with hN
  have hNx : ∀ x, |x| < r + N x * (r / 2) := by
    intro x
    have h1 : |x| / (r / 2) ≤ N x := Nat.le_ceil _
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  refine ⟨fun x => Γ (N x) x, fun x => ?_, ?_⟩
  · refine S.at_congr (hΓ1 (N x) x (abs_lt.mp (hNx x))) ?_
    have h1 : ∀ᶠ y in 𝓝 x, |y| < r + N x * (r / 2) :=
      (continuous_abs.isOpen_preimage _ isOpen_Iio).mem_nhds (hNx x)
    filter_upwards [h1] with y hy
    exact hag _ _ y hy (hNx y)
  · simp only
    rw [(hΓ2 (N 0)).eq_of_nhds, h0]

section Global

variable [T2Space Y] {γ : ℝ → Y} (hγ : ∀ x, At U γ x)

include hγ

theorem no_fold (x₁ x₂ : ℝ) : ¬ ∀ᶠ y in 𝓝 0, γ (x₁ + y) = γ (x₂ + -y) := by
  intro h
  have h1 : ∀ y ∈ univ, γ (x₁ + y) = γ (x₂ + -y) :=
    S.agree (γ := fun y => γ (x₁ + y)) (γ' := fun y => γ (x₂ + -y)) isPreconnected_univ
      (fun x _ => at_shift.mpr (hγ _))
      (fun x _ => S.at_neg (γ := fun y => γ (x₂ + y)) (at_shift.mpr (hγ _))) (mem_univ 0) h
  obtain ⟨r, hr, hinj⟩ := S.inj _ (hγ ((x₁ + x₂) / 2))
  have h2 := h1 ((x₂ - x₁) / 2 + r / 2) (mem_univ _)
  have h3 : r / 2 = -(r / 2) := by
    refine hinj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
    simp only
    convert h2 using 2 <;> ring
  linarith

theorem eq_shift {x₁ x₂ : ℝ} (h : γ x₁ = γ x₂) (y : ℝ) : γ (x₂ + y) = γ (x₁ + y) := by
  rcases S.at_uniq (hγ x₁) (hγ x₂) h with h1 | h1
  · exact S.agree (γ := fun y => γ (x₂ + y)) (γ' := fun y => γ (x₁ + y)) isPreconnected_univ
      (fun x _ => at_shift.mpr (hγ _)) (fun x _ => at_shift.mpr (hγ _)) (mem_univ 0) h1 y (mem_univ y)
  · exact absurd h1 (S.no_fold hγ x₂ x₁)

theorem exists_period (hK : IsCompact K) : ∃ d > 0, ∀ y, γ (y + d) = γ y := by
  obtain ⟨r, hr, hu⟩ := S.uniform hK
  set ρ := min (r / 4) (1 / 4) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hρ1 : ρ ≤ r / 4 := min_le_left _ _
  have hρ2 : ρ ≤ 1 / 4 := min_le_right _ _
  choose! σ hσ0 hσ using hu
  have hcov : ∀ P ∈ K, σ P '' Ioo (-ρ) ρ ∈ 𝓝[K] P := by
    intro P hP
    have h1 := S.at_nhds (hσ P hP 0 (by simpa using hr))
    rw [hσ0 P hP] at h1
    exact h1 (image_mem_map (Ioo_mem_nhds (by linarith) hρ0))
  obtain ⟨t, ht, htK⟩ := hK.elim_nhdsWithin_subcover (fun P => σ P '' Ioo (-ρ) ρ) hcov
  have hmem : ∀ n : ℕ, ∃ P : t, γ n ∈ σ P '' Ioo (-ρ) ρ := by
    intro n
    have := htK (S.at_mem (hγ n))
    simp only [mem_iUnion] at this
    obtain ⟨P, hP, h⟩ := this
    exact ⟨⟨P, hP⟩, h⟩
  choose f hf using hmem
  obtain ⟨n, m, hnm, hfe⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨a, ha, hna⟩ := hf n
  obtain ⟨b, hb, hmb⟩ := hf m
  rw [← hfe] at hmb
  have hPK : (f n : Y) ∈ K := ht _ (f n).2
  have habs : ∀ y, |y| < r / 2 → |a + y| < r := fun y hy => by
    have : |a| < ρ := abs_lt.mpr ha
    linarith [abs_add_le a y]
  have hba : |b - a| < 1 / 2 ∧ |b - a| < r / 2 := by
    have h1 : |a| < ρ := abs_lt.mpr ha
    have h2 : |b| < ρ := abs_lt.mpr hb
    have h3 := abs_sub b a
    constructor <;> linarith
  have h0r : (0 : ℝ) ∈ Ioo (-(r / 2)) (r / 2) := ⟨by linarith, by linarith⟩
  have key : ∃ c : ℝ, |c| < 1 / 2 ∧ γ (n + c) = γ m := by
    rcases S.at_uniq (hσ _ hPK a (by simpa using habs 0 (by simpa using hr))) (hγ n) hna with h1 | h1
    · refine ⟨b - a, hba.1, ?_⟩
      have := S.agree (γ := fun y => γ (n + y)) (γ' := fun y => σ (f n) (a + y))
        (I := Ioo (-(r / 2)) (r / 2)) isPreconnected_Ioo
        (fun x _ => at_shift.mpr (hγ _))
        (fun x hx => at_shift.mpr (hσ _ hPK _ (habs x (abs_lt.mpr hx)))) h0r h1 (b - a)
        (abs_lt.mp hba.2)
      simp only [add_sub_cancel] at this
      rw [this, hmb]
    · refine ⟨-(b - a), by rw [abs_neg]; exact hba.1, ?_⟩
      have := S.agree (γ := fun y => γ (n + y)) (γ' := fun y => σ (f n) (a + -y))
        (I := Ioo (-(r / 2)) (r / 2)) isPreconnected_Ioo
        (fun x _ => at_shift.mpr (hγ _))
        (fun x hx => S.at_neg (γ := fun y => σ (f n) (a + y)) (at_shift.mpr
          (hσ _ hPK _ (habs (-x) (by rw [abs_neg]; exact abs_lt.mpr hx))))) h0r h1 (-(b - a))
        (abs_lt.mp (by rw [abs_neg]; exact hba.2))
      simp only [neg_neg, add_sub_cancel] at this
      rw [this, hmb]
  obtain ⟨c, hc, hcm⟩ := key
  have hne : (n : ℝ) + c ≠ m := by
    intro h
    have h1 : (1 : ℝ) ≤ |(n : ℝ) - m| := by
      have : (n : ℤ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hnm)
      have h2 : (1 : ℤ) ≤ |(n : ℤ) - m| := Int.one_le_abs this
      exact_mod_cast h2
    have h2 : (n : ℝ) - m = -c := by linarith
    rw [h2, abs_neg] at h1
    linarith
  rcases lt_or_gt_of_ne hne with h1 | h1
  · refine ⟨m - (n + c), by linarith, fun y => ?_⟩
    have := S.eq_shift hγ hcm (y - (n + c))
    convert this using 2 <;> ring
  · refine ⟨n + c - m, by linarith, fun y => ?_⟩
    have := S.eq_shift hγ hcm.symm (y - m)
    convert this using 2 <;> ring

/-- The lines are periodic, and injective modulo the period. -/
theorem exists_min_period (hK : IsCompact K) :
    ∃ T > 0, ∀ x y, γ x = γ y ↔ ∃ k : ℤ, y = x + k * T := by
  let H : AddSubgroup ℝ :=
    { carrier := {d | ∀ y, γ (y + d) = γ y}
      add_mem' := fun {a b} ha hb y => by rw [← add_assoc, hb, ha]
      zero_mem' := fun y => by rw [add_zero]
      neg_mem' := fun {a} ha y => by rw [← ha (y + -a), neg_add_cancel_right] }
  obtain ⟨d, hd, hdp⟩ := S.exists_period hγ hK
  obtain ⟨r, hr, hinj⟩ := S.inj _ (hγ 0)
  have hdH : d ∈ H := hdp
  have hbot : H ≠ ⊥ := by
    intro h
    rw [h, AddSubgroup.mem_bot] at hdH
    exact hd.ne' hdH
  have hdisj : Disjoint (H : Set ℝ) (Ioo 0 r) := by
    rw [Set.disjoint_left]
    intro a ha har
    have h1 : γ (0 + a) = γ 0 := ha 0
    have : a = 0 := by
      refine hinj ⟨by linarith [har.1], har.2⟩ ⟨by linarith, hr⟩ ?_
      simpa using h1
    exact har.1.ne' this
  obtain ⟨T, hT⟩ := AddSubgroup.exists_isLeast_pos hbot hr hdisj
  have hH := AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos hT
  refine ⟨T, hT.1.2, fun x y => ⟨fun h => ?_, ?_⟩⟩
  · have h1 : y - x ∈ H := fun z => by
      have := S.eq_shift hγ h (z - x)
      convert this using 2 <;> ring
    rw [← hH, AddSubgroup.mem_zmultiples_iff] at h1
    obtain ⟨k, hk⟩ := h1
    exact ⟨k, by rw [zsmul_eq_mul] at hk; linarith⟩
  · rintro ⟨k, rfl⟩
    have h1 : (k : ℝ) * T ∈ H := by
      rw [← zsmul_eq_mul]
      exact H.zsmul_mem hT.1.1 k
    exact (h1 x).symm

theorem range_mem_nhds {P : Y} (hP : P ∈ range γ) : range γ ∈ 𝓝[K] P := by
  obtain ⟨x, rfl⟩ := hP
  exact S.at_nhds (hγ x) (mem_map.mpr (univ_mem' fun y => mem_range_self y))

theorem range_eq {δ : ℝ → Y} (hδ : ∀ x, At U δ x) {x y : ℝ} (h : γ x = δ y) : range γ = range δ := by
  have key : ∀ {γ δ : ℝ → Y}, (∀ x, At U γ x) → (∀ x, At U δ x) → ∀ {x y : ℝ}, γ x = δ y →
      range δ ⊆ range γ := by
    intro γ δ hγ hδ x y h
    rintro _ ⟨z, rfl⟩
    rcases S.at_uniq (hγ x) (hδ y) h with h1 | h1
    · have := S.agree (γ := fun z => δ (y + z)) (γ' := fun z => γ (x + z)) isPreconnected_univ
        (fun x _ => at_shift.mpr (hδ _)) (fun x _ => at_shift.mpr (hγ _)) (mem_univ 0) h1 (z - y)
        (mem_univ _)
      simp only [add_sub_cancel] at this
      exact ⟨_, this.symm⟩
    · have := S.agree (γ := fun z => δ (y + z)) (γ' := fun z => γ (x + -z)) isPreconnected_univ
        (fun x _ => at_shift.mpr (hδ _))
        (fun w _ => S.at_neg (γ := fun z => γ (x + z)) (at_shift.mpr (hγ _))) (mem_univ 0) h1 (z - y)
        (mem_univ _)
      simp only [add_sub_cancel] at this
      exact ⟨_, this.symm⟩
  exact Subset.antisymm (key hδ hγ h.symm) (key hγ hδ h)

end Global

/-- A compact one-dimensional set is a finite disjoint union of circles. -/
theorem exists_circles [T2Space Y] (hK : IsCompact K) :
    ∃ (ι : Type u) (_ : Finite ι) (γ : ι → ℝ → Y) (T : ι → ℝ), (∀ i, 0 < T i) ∧
      (∀ i x, At U (γ i) x) ∧ (∀ P ∈ K, ∃ i x, γ i x = P) ∧
      (∀ i (k : ℤ) x, γ i (x + k * T i) = γ i x) ∧
      ∀ i j x y, γ i x = γ j y → i = j ∧ ∃ k : ℤ, y = x + k * T i := by
  have hg : ∀ P : K, ∃ γ : ℝ → Y, (∀ x, At U γ x) ∧ γ 0 = P := fun P => S.exists_global hK P.2
  choose Γ hΓ hΓ0 using hg
  set R : Set (Set Y) := range fun P : K => range (Γ P) with hR
  have hfin : R.Finite := by
    have hcov : ∀ P (hP : P ∈ K), range (Γ ⟨P, hP⟩) ∈ 𝓝[K] P := fun P hP =>
      S.range_mem_nhds (hΓ _) ⟨0, hΓ0 ⟨P, hP⟩⟩
    obtain ⟨t, ht⟩ := hK.elim_nhdsWithin_subcover' _ hcov
    refine (t.finite_toSet.image fun P => range (Γ P)).subset ?_
    rintro _ ⟨P, rfl⟩
    have h1 := ht P.2
    simp only [mem_iUnion] at h1
    obtain ⟨Q, hQ, x, hx⟩ := h1
    refine ⟨Q, hQ, ?_⟩
    exact S.range_eq (hΓ _) (hΓ _) (hx.trans (hΓ0 P).symm)
  have hch : ∀ A : R, ∃ P : K, range (Γ P) = A := fun A => A.2
  choose c hc using hch
  have hper := fun A : R => S.exists_min_period (hΓ (c A)) hK
  choose T hT0 hT using hper
  refine ⟨R, hfin.to_subtype, fun A => Γ (c A), T, hT0, fun A => hΓ _, ?_, ?_, ?_⟩
  · intro P hP
    have h1 : range (Γ ⟨P, hP⟩) ∈ R := ⟨⟨P, hP⟩, rfl⟩
    have h2 : P ∈ range (Γ (c ⟨_, h1⟩)) := by
      rw [hc]
      exact ⟨0, hΓ0 ⟨P, hP⟩⟩
    obtain ⟨x, hx⟩ := h2
    exact ⟨_, x, hx⟩
  · intro A k x
    exact ((hT A x _).mpr ⟨k, rfl⟩).symm
  · intro A B x y h
    have h1 : A = B := by
      apply Subtype.ext
      rw [← hc A, ← hc B]
      exact S.range_eq (hΓ _) (hΓ _) h
    subst h1
    exact ⟨rfl, (hT A x y).mp h⟩

end LineSys

end SurfaceEmbedding.HeightLift
