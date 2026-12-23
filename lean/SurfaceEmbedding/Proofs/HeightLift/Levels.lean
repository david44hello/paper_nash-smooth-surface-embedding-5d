-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.Local

@[expose] public section

/-!
# Isotopies on one level, gluing, and the induction on the height

An isotopy of maps on one compact level of `h` gives a map that changes from one to the other as the
height passes this level. With this and local lifts at every height, a lift is built by moving the
height upwards.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `X` and `Y` are joined on `K` by a family of maps that are immersions along the levels of `h` and
injective on `K`. -/
def IsoOn (h : M → ℝ) (K : Set M) (X Y : M → V) : Prop :=
  ∃ F : ℝ → M → V, (∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, Nice h F τ p) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, InjOn (F τ) K) ∧
    (∀ p ∈ K, ∀ᶠ q in 𝓝 p, F 0 q = X q) ∧ ∀ p ∈ K, ∀ᶠ q in 𝓝 p, F 1 q = Y q

/-- `X` and `Y` are joined on `K` as in `IsoOn`, with values on `K` in the set `S`. -/
def IsoIn (h : M → ℝ) (K : Set M) (S : Set V) (X Y : M → V) : Prop :=
  ∃ F : ℝ → M → V, (∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, Nice h F τ p) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, InjOn (F τ) K) ∧
    (∀ p ∈ K, ∀ᶠ q in 𝓝 p, F 0 q = X q) ∧ (∀ p ∈ K, ∀ᶠ q in 𝓝 p, F 1 q = Y q) ∧
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, F τ p ∈ S

theorem isoIn_univ {h : M → ℝ} {K : Set M} {X Y : M → V} : IsoIn h K univ X Y ↔ IsoOn h K X Y :=
  ⟨fun ⟨F, h1, h2, h3, h4, _⟩ => ⟨F, h1, h2, h3, h4⟩,
    fun ⟨F, h1, h2, h3, h4⟩ => ⟨F, h1, h2, h3, h4, fun _ _ _ _ => mem_univ _⟩⟩

/-- `X` is an immersion along the level `t` and injective on it. -/
def Good (h : M → ℝ) (X : M → V) (t : ℝ) : Prop :=
  (∀ p, h p = t → Nice h (fun _ => X) 0 p) ∧ InjOn X (h ⁻¹' {t})

theorem Good.congr {h : M → ℝ} {X Y : M → V} {t : ℝ} (hX : Good h X t)
    (hXY : ∀ p, h p = t → ∀ᶠ q in 𝓝 p, X q = Y q) : Good h Y t := by
  refine ⟨fun p hp => (hX.1 p hp).congr ?_, fun p hp q hq hpq => hX.2 hp hq ?_⟩
  · exact (continuousAt_snd (p := ((0 : ℝ), p))).eventually (hXY p hp)
  · rw [(hXY p hp).self_of_nhds, (hXY q hq).self_of_nhds, hpq]

section Iso

variable {h : M → ℝ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) {K : Set M} {X Y Z : M → V}

/-- The smooth step, with values in `[0, 1]`. -/
theorem smoothTransition_mem (x : ℝ) : Real.smoothTransition x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

theorem contDiffAt_step (a b : ℝ) (y : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => Real.smoothTransition (a * y.1 + b)) y :=
  Real.smoothTransition.contDiff.contDiffAt.comp y (by fun_prop)

include hh

theorem isoOn_refl (hX : ∀ p ∈ K, Nice h (fun _ => X) 0 p) (hi : InjOn X K) : IsoOn h K X X :=
  ⟨fun _ => X, fun τ _ p hp => (hX p hp).const_any hh τ, fun _ _ => hi,
    fun _ _ => Eventually.of_forall fun _ => rfl, fun _ _ => Eventually.of_forall fun _ => rfl⟩

theorem IsoOn.symm (hXY : IsoOn h K X Y) : IsoOn h K Y X := by
  obtain ⟨F, h1, h2, h3, h4⟩ := hXY
  refine ⟨fun τ => F (1 - τ), fun τ hτ p hp => ?_, fun τ hτ => ?_, ?_, ?_⟩
  · refine Nice.subst (F := F) (σ := fun y => 1 - y.1) hh (Eventually.of_forall fun y => by fun_prop)
      (h1 (1 - τ) ?_ p hp)
    constructor <;> linarith [hτ.1, hτ.2]
  · exact h2 (1 - τ) (by constructor <;> linarith [hτ.1, hτ.2])
  · simpa using h4
  · simpa using h3

theorem IsoIn.trans {S : Set V} (hXY : IsoIn h K S X Y) (hYZ : IsoIn h K S Y Z) :
    IsoIn h K S X Z := by
  obtain ⟨F, a1, a2, a3, a4, a5⟩ := hXY
  obtain ⟨G, b1, b2, b3, b4, b5⟩ := hYZ
  set s := Real.smoothTransition with hs
  set A : ℝ → M → V := fun τ => F (s (3 * τ + 0)) with hA
  set B : ℝ → M → V := fun τ => G (s (3 * τ + -2)) with hB
  have hA' : ∀ τ, ∀ p ∈ K, Nice h A τ p := fun τ p hp =>
    Nice.subst (F := F) (σ := fun y => s (3 * y.1 + 0)) hh
      (Eventually.of_forall fun y => contDiffAt_step 3 0 y)
      (a1 _ (smoothTransition_mem _) p hp)
  have hB' : ∀ τ, ∀ p ∈ K, Nice h B τ p := fun τ p hp =>
    Nice.subst (F := G) (σ := fun y => s (3 * y.1 + -2)) hh
      (Eventually.of_forall fun y => contDiffAt_step 3 (-2) y)
      (b1 _ (smoothTransition_mem _) p hp)
  have hAB : ∀ p ∈ K, ∀ᶠ z : ℝ × M in 𝓝 (1 / 2, p), A z.1 z.2 = B z.1 z.2 := by
    intro p hp
    have c1 : ∀ᶠ z : ℝ × M in 𝓝 ((1 / 2 : ℝ), p), z.1 ∈ Ioo (1 / 3 : ℝ) (2 / 3) :=
      continuousAt_fst.eventually_mem (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [c1, continuousAt_snd.eventually (a4 p hp),
      continuousAt_snd.eventually (b3 p hp)] with z hz h1 h2
    have e1 : s (3 * z.1 + 0) = 1 := Real.smoothTransition.one_of_one_le (by linarith [hz.1])
    have e2 : s (3 * z.1 + -2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [hz.2])
    simp only [hA, hB, e1, e2]
    exact h1.trans h2.symm
  set C : ℝ → M → V := fun τ => if τ < 1 / 2 then A τ else B τ with hC
  refine ⟨C, fun τ _ p hp => ?_, fun τ _ => ?_, fun p hp => ?_, fun p hp => ?_, fun τ _ p hp => ?_⟩
  · rcases lt_trichotomy τ (1 / 2) with hτ | hτ | hτ
    · refine (hA' τ p hp).congr ?_
      have c1 : ∀ᶠ z : ℝ × M in 𝓝 (τ, p), z.1 < 1 / 2 :=
        continuousAt_fst.eventually_mem (Iio_mem_nhds hτ)
      filter_upwards [c1] with z hz
      simp only [hC, show z.1 < 1 / 2 from hz, ite_true]
    · subst hτ
      refine (hA' _ p hp).congr ?_
      filter_upwards [hAB p hp] with z hz
      by_cases h1 : z.1 < 1 / 2
      · simp only [hC, h1, ite_true]
      · simp only [hC, h1, ite_false]
        exact hz
    · refine (hB' τ p hp).congr ?_
      have c1 : ∀ᶠ z : ℝ × M in 𝓝 (τ, p), 1 / 2 < z.1 :=
        continuousAt_fst.eventually_mem (Ioi_mem_nhds hτ)
      filter_upwards [c1] with z hz
      simp only [hC, not_lt.mpr hz.le, ite_false]
  · by_cases h1 : τ < 1 / 2
    · simp only [hC, h1, ite_true]
      exact a2 _ (smoothTransition_mem _)
    · simp only [hC, h1, ite_false]
      exact b2 _ (smoothTransition_mem _)
  · filter_upwards [a3 p hp] with q hq
    have e1 : s (3 * 0 + 0) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have e2 : (0 : ℝ) < 1 / 2 := by norm_num
    simp only [hC, e2, ite_true, hA, e1, hq]
  · filter_upwards [b4 p hp] with q hq
    have e1 : s (3 * 1 + -2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have e2 : ¬ (1 : ℝ) < 1 / 2 := by norm_num
    simp only [hC, e2, ite_false, hB, e1, hq]
  · by_cases h1 : τ < 1 / 2
    · simp only [hC, h1, ite_true]
      exact a5 _ (smoothTransition_mem _) p hp
    · simp only [hC, h1, ite_false]
      exact b5 _ (smoothTransition_mem _) p hp

theorem IsoOn.trans (hXY : IsoOn h K X Y) (hYZ : IsoOn h K Y Z) : IsoOn h K X Z :=
  isoIn_univ.mp ((isoIn_univ.mpr hXY).trans hh (isoIn_univ.mpr hYZ))

end Iso

section Glue

variable {h : M → ℝ} (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (hp : IsProperMap h)

omit [ChartedSpace (E 2) M] in
include hp in
theorem eventually_level {P : M → Prop} {t : ℝ} (H : ∀ p, h p = t → ∀ᶠ q in 𝓝 p, P q) :
    ∃ δ > 0, ∀ q, |h q - t| < δ → P q := by
  have h1 := hp.isClosedMap.eventually_nhds_fiber (p := P) t fun x hx => H x hx
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp h1
  exact ⟨δ, hδ, fun q hq => h2 (y := h q) (by simpa [Real.dist_eq] using hq) q rfl⟩

omit [ChartedSpace (E 2) M] in
include hp in
theorem isCompact_level (t : ℝ) : IsCompact (h ⁻¹' {t}) := hp.isCompact_preimage isCompact_singleton

include hh hp

/-- Being good is an open condition on the level. -/
theorem Good.near [T2Space M] {X : M → V} {t : ℝ} (hX : Good h X t) :
    ∃ δ > 0, ∀ t', |t' - t| < δ → Good h X t' := by
  obtain ⟨O, hO, hK, h1, h2⟩ := exists_open_nice (F := fun _ => X) hh.continuous (isCompact_level hp t)
    (fun τ _ p hp => (hX.1 p hp).const_any hh τ) (fun τ _ p hp q hq _ he => hX.2 hp hq he)
  obtain ⟨δ, hδ, h3⟩ := eventually_level hp (P := fun q => q ∈ O) (t := t)
    fun p hp => hO.mem_nhds (hK hp)
  refine ⟨δ, hδ, fun t' ht' => ⟨fun p hp => ?_, fun p hp q hq he => ?_⟩⟩
  · exact h1 0 (by simp) p (h3 p (by rw [hp]; exact ht'))
  · have hp' : h p = t' := hp
    have hq' : h q = t' := hq
    exact h2 0 (by simp) p (h3 p (by rw [hp']; exact ht')) q (h3 q (by rw [hq']; exact ht'))
      (hp'.trans hq'.symm) he

/-- Gluing at a level. -/
theorem IsoOn.glue [T2Space M] {X Y : M → V} {t : ℝ} (hXY : IsoOn h (h ⁻¹' {t}) X Y) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ > 0, δ < δ₀ ∧ ∃ Z : M → V, (∀ q, h q < t - δ / 2 → Z q = X q) ∧
      (∀ q, t + δ / 2 < h q → Z q = Y q) ∧ ∀ t', |t' - t| < δ → Good h Z t' := by
  obtain ⟨F, a1, a2, a3, a4⟩ := hXY
  obtain ⟨O, hO, hK, h1, h2⟩ := exists_open_nice (F := F) hh.continuous (isCompact_level hp t)
    a1 (fun τ hτ p hp q hq _ he => a2 τ hτ hp hq he)
  obtain ⟨δ₁, hδ₁, h3⟩ := eventually_level hp
    (P := fun q => q ∈ O ∧ F 0 q = X q ∧ F 1 q = Y q) (t := t)
    fun p hp => (hO.eventually_mem (hK hp)).and ((a3 p hp).and (a4 p hp))
  set δ := min δ₁ (δ₀ / 2) with hδ
  have hδpos : 0 < δ := lt_min hδ₁ (by linarith)
  set μ : ℝ → ℝ := fun x => Real.smoothTransition (δ⁻¹ * (x - t) + 1 / 2) with hμ
  have hμs : ∀ y : ℝ × ℝ, ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => μ y.2) y := fun y =>
    Real.smoothTransition.contDiff.contDiffAt.comp y (by fun_prop)
  have hμ0 : ∀ x, x ≤ t - δ / 2 → μ x = 0 := by
    intro x hx
    refine Real.smoothTransition.zero_of_nonpos ?_
    have : δ⁻¹ * (x - t) ≤ δ⁻¹ * (-(δ / 2)) := by gcongr; linarith
    have e : δ⁻¹ * (-(δ / 2)) = -(1 / 2) := by field_simp
    linarith
  have hμ1 : ∀ x, t + δ / 2 ≤ x → μ x = 1 := by
    intro x hx
    refine Real.smoothTransition.one_of_one_le ?_
    have : δ⁻¹ * (δ / 2) ≤ δ⁻¹ * (x - t) := by gcongr; linarith
    have e : δ⁻¹ * (δ / 2) = 1 / 2 := by field_simp
    linarith
  set Z : M → V := fun q => if h q < t - δ / 2 then X q else if t + δ / 2 < h q then Y q
    else F (μ (h q)) q with hZ
  have hZF : ∀ q, |h q - t| < δ → Z q = F (μ (h q)) q := by
    intro q hq
    have h4 := h3 q (hq.trans_le (min_le_left _ _))
    by_cases c1 : h q < t - δ / 2
    · simp only [hZ, c1, ite_true, hμ0 _ c1.le, h4.2.1]
    · by_cases c2 : t + δ / 2 < h q
      · simp only [hZ, c1, ite_false, c2, ite_true, hμ1 _ c2.le, h4.2.2]
      · simp only [hZ, c1, ite_false, c2]
  refine ⟨δ, hδpos, (min_le_right _ _).trans_lt (by linarith), Z, ?_, ?_, ?_⟩
  · intro q hq
    simp only [hZ, hq, ite_true]
  · intro q hq
    have : ¬ h q < t - δ / 2 := by linarith
    simp only [hZ, this, ite_false, hq, ite_true]
  · intro t' ht'
    refine ⟨fun p hp => ?_, fun p hp q hq he => ?_⟩
    · have hp1 : |h p - t| < δ := by rw [hp]; exact ht'
      have n1 : Nice h (fun _ q => F (μ (h q)) q) 0 p :=
        Nice.subst (F := F) (σ := fun y => μ y.2) hh (Eventually.of_forall hμs)
          (h1 _ (smoothTransition_mem _) p (h3 p (hp1.trans_le (min_le_left _ _))).1)
      refine n1.congr ?_
      have c1 : ∀ᶠ q in 𝓝 p, |h q - t| < δ :=
        (((hh.continuous.sub continuous_const).abs).isOpen_preimage _ isOpen_Iio).mem_nhds hp1
      filter_upwards [continuousAt_snd.eventually c1] with z hz
      exact (hZF _ hz).symm
    · have hp' : h p = t' := hp
      have hq' : h q = t' := hq
      have hp1 : |h p - t| < δ := by rw [hp']; exact ht'
      have hq1 : |h q - t| < δ := by rw [hq']; exact ht'
      rw [hZF p hp1, hZF q hq1, hp', hq'] at he
      exact h2 _ (smoothTransition_mem _) p (h3 p (hp1.trans_le (min_le_left _ _))).1 q
        (h3 q (hq1.trans_le (min_le_left _ _))).1 (hp'.trans hq'.symm) he

end Glue

section Induction

variable [T2Space M] {h : M → ℝ}

/-- `X` is good up to a height above `b`, and in the class `Cls` just above `b`. -/
def GoodTo (h : M → ℝ) (Cls : ℝ → (M → V) → Prop) (X : M → V) (b : ℝ) : Prop :=
  ∃ ε > 0, (∀ t < b + ε, Good h X t) ∧ ∀ t ∈ Ioo b (b + ε), Cls t X

variable (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h) (hp : IsProperMap h) {Cls : ℝ → (M → V) → Prop}
  (hloc : ∀ t, ∃ X : M → V, ∃ ε > 0, Good h X t ∧
    ∀ t', t' ≠ t → |t' - t| < ε → Good h X t' ∧ Cls t' X)
  (hiso : ∀ t X Y, Cls t X → Cls t Y → IsoOn h (h ⁻¹' {t}) X Y)
  (hcongr : ∀ t (X Y : M → V), Cls t X → (∀ p, h p = t → ∀ᶠ q in 𝓝 p, X q = Y q) → Cls t Y)

include hh hp hloc hiso hcongr

/-- One step upwards: a map that is good up to a point just below `c` is continued beyond `c`. -/
theorem GoodTo.step {X : M → V} {b c ε : ℝ} (hbc : b < c) (hε : 0 < ε) (hX1 : ∀ t < b + ε, Good h X t)
    (hX2 : ∀ t ∈ Ioo b (b + ε), Cls t X) {Y : M → V} {η : ℝ} (hη : 0 < η) (hcb : c - η < b)
    (hY1 : Good h Y c) (hY2 : ∀ t', t' ≠ c → |t' - c| < η → Good h Y t' ∧ Cls t' Y) :
    ∃ Z, GoodTo h Cls Z c ∧ ∀ q, h q ≤ b → Z q = X q := by
  set t := (b + min (b + ε) c) / 2 with ht
  have h1 : b < min (b + ε) c := lt_min (by linarith) hbc
  have h2 : min (b + ε) c ≤ b + ε := min_le_left _ _
  have h3 : min (b + ε) c ≤ c := min_le_right _ _
  have htb : b < t := by linarith
  have htε : t < b + ε := by linarith
  have htc : t < c := by linarith
  have hY3 := hY2 t htc.ne (by rw [abs_lt]; constructor <;> linarith)
  obtain ⟨δ, hδ, hδ', Z, hZ1, hZ2, hZ3⟩ :=
    (hiso t X Y (hX2 t ⟨htb, htε⟩) hY3.2).glue hh hp (sub_pos.mpr htb)
  have hcont : Continuous h := hh.continuous
  have hZY : ∀ s, t + δ / 2 < s → ∀ p, h p = s → ∀ᶠ q in 𝓝 p, Y q = Z q := by
    intro s hs p hps
    filter_upwards [(isOpen_Ioi.preimage hcont).mem_nhds (show t + δ / 2 < h p by rw [hps]; exact hs)]
      with q hq using (hZ2 q hq).symm
  have hZX : ∀ s, s < t - δ / 2 → ∀ p, h p = s → ∀ᶠ q in 𝓝 p, X q = Z q := by
    intro s hs p hps
    filter_upwards [(isOpen_Iio.preimage hcont).mem_nhds (show h p < t - δ / 2 by rw [hps]; exact hs)]
      with q hq using (hZ1 q hq).symm
  refine ⟨Z, ⟨η, hη, fun s hs => ?_, fun s hs => ?_⟩, fun q hq => hZ1 q (by linarith)⟩
  · rcases lt_or_ge s (t - δ / 2) with h4 | h4
    · exact (hX1 s (by linarith)).congr (hZX s h4)
    · rcases lt_or_ge (t + δ / 2) s with h5 | h5
      · refine Good.congr ?_ (hZY s h5)
        rcases eq_or_ne s c with rfl | hsc
        · exact hY1
        · exact (hY2 s hsc (by rw [abs_lt]; constructor <;> linarith)).1
      · exact hZ3 s (by rw [abs_lt]; constructor <;> linarith)
  · refine hcongr s Y Z (hY2 s hs.1.ne' ?_).2 (hZY s (by linarith [hs.1]))
    rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]

/-- Continuation to any height. -/
theorem GoodTo.extend {X : M → V} {a : ℝ} (hX : GoodTo h Cls X a) {B : ℝ} (hB : a ≤ B) :
    ∃ Z, GoodTo h Cls Z B ∧ ∀ q, h q ≤ a → Z q = X q := by
  set T : Set ℝ := {b | a ≤ b ∧ b ≤ B ∧ ∃ Z, GoodTo h Cls Z b ∧ ∀ q, h q ≤ a → Z q = X q} with hT
  have haT : a ∈ T := ⟨le_rfl, hB, X, hX, fun _ _ => rfl⟩
  have hbdd : BddAbove T := ⟨B, fun b hb => hb.2.1⟩
  set c := sSup T with hc
  have hac : a ≤ c := le_csSup hbdd haT
  have hcB : c ≤ B := csSup_le ⟨a, haT⟩ fun b hb => hb.2.1
  have hcT : c ∈ T := by
    obtain ⟨Y, η, hη, hY1, hY2⟩ := hloc c
    obtain ⟨b, hb, hbc⟩ := exists_lt_of_lt_csSup ⟨a, haT⟩ (show c - η < sSup T by linarith)
    have hbc' : b ≤ c := le_csSup hbdd hb
    rcases hbc'.eq_or_lt with h1 | h1
    · rw [← h1]; exact hb
    · obtain ⟨hab, hbB, Z, ⟨ε, hε, hZ1, hZ2⟩, hZX⟩ := hb
      obtain ⟨Z', hZ', hZZ⟩ := GoodTo.step hh hp hloc hiso hcongr h1 hε hZ1 hZ2 hη hbc hY1 hY2
      exact ⟨hac, hcB, Z', hZ', fun q hq => (hZZ q (hq.trans hab)).trans (hZX q hq)⟩
  obtain ⟨-, -, Z, ⟨ε, hε, hZ1, hZ2⟩, hZX⟩ := hcT
  rcases hcB.eq_or_lt with h1 | h1
  · exact ⟨Z, h1 ▸ ⟨ε, hε, hZ1, hZ2⟩, hZX⟩
  · exfalso
    set c' := c + min (ε / 2) (B - c) with hc'
    have h2 : 0 < min (ε / 2) (B - c) := lt_min (by linarith) (by linarith)
    have h3 : min (ε / 2) (B - c) ≤ ε / 2 := min_le_left _ _
    have h4 : min (ε / 2) (B - c) ≤ B - c := min_le_right _ _
    have : c' ∈ T := by
      refine ⟨by linarith, by linarith, Z, ⟨ε / 2, by linarith, fun t ht => hZ1 t (by linarith),
        fun t ht => hZ2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, hZX⟩
    linarith [le_csSup hbdd this]

/-- Local lifts whose restrictions to the nearby levels are isotopic give a global lift. -/
theorem exists_good (hb : BddBelow (range h)) : ∃ X : M → V, ∀ t, Good h X t := by
  obtain ⟨m, hm⟩ := hb
  have hm' : ∀ p, m ≤ h p := fun p => hm ⟨p, rfl⟩
  obtain ⟨X₀, η, hη, -, hX₀⟩ := hloc (m - 1)
  have h0 : GoodTo h Cls X₀ (m - 1) := by
    refine ⟨min η 1, lt_min hη one_pos, fun t ht => ?_, fun t ht => ?_⟩
    · have ht' : t < m := by linarith [min_le_right η 1]
      exact ⟨fun p hp => absurd (hm' p) (by linarith), fun p hp => absurd (hm' p) (by
        have : h p = t := hp
        linarith)⟩
    · refine (hX₀ t ht.1.ne' ?_).2
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_left η 1]
  have hstep : ∀ (n : ℕ) (Y : {Y : M → V // GoodTo h Cls Y (m - 1 + n)}),
      ∃ Z : {Z : M → V // GoodTo h Cls Z (m - 1 + (n + 1 : ℕ))},
        ∀ q, h q ≤ m - 1 + n → Z.1 q = Y.1 q := by
    intro n Y
    obtain ⟨Z, hZ1, hZ2⟩ := GoodTo.extend hh hp hloc hiso hcongr Y.2
      (B := m - 1 + (n + 1 : ℕ)) (by push_cast; linarith)
    exact ⟨⟨Z, hZ1⟩, hZ2⟩
  choose next hnext using hstep
  let Xs : ∀ n : ℕ, {Y : M → V // GoodTo h Cls Y (m - 1 + n)} := fun n =>
    Nat.rec ⟨X₀, by simpa using h0⟩ next n
  have hXs : ∀ (n : ℕ) (q : M), h q ≤ m - 1 + n → (Xs (n + 1)).1 q = (Xs n).1 q := fun n q hq =>
    hnext n (Xs n) q hq
  have hXs' : ∀ (n k : ℕ) (q : M), h q ≤ m - 1 + n → (Xs (n + k)).1 q = (Xs n).1 q := by
    intro n k q hq
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← add_assoc, hXs (n + k) q (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]), ih]
  set N : M → ℕ := fun q => ⌈h q - (m - 1)⌉₊ with hN
  have hNle : ∀ q, h q ≤ m - 1 + N q := fun q => by linarith [Nat.le_ceil (h q - (m - 1))]
  refine ⟨fun q => (Xs (N q)).1 q, fun t => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (t - (m - 1))
  have key : ∀ q, h q ≤ m - 1 + n → (Xs (N q)).1 q = (Xs n).1 q := by
    intro q hq
    have h1 : N q ≤ n := Nat.ceil_le.mpr (by linarith)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
    rw [hk]
    exact (hXs' (N q) k q (hNle q)).symm
  obtain ⟨ε, hε, h1, -⟩ := (Xs n).2
  refine (h1 t (by linarith)).congr fun p hp => ?_
  filter_upwards [(isOpen_Iio.preimage hh.continuous).mem_nhds
    (show h p < m - 1 + n by rw [hp]; linarith)] with q hq
  exact (key q (le_of_lt hq)).symm

end Induction

end SurfaceEmbedding.HeightLift
