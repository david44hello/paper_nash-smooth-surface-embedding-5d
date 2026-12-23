-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Expansion.Step

@[expose] public section

/-!
# The recursion for the correctors

For correctors `u₀, u₁, …` (the corrector `uᵢ` has the factor `zⁱ⁺¹`) the first derivatives of the map
`G + ∑ zⁱ⁺¹ uᵢ(G; x/z)` are `∑ zⁱ Aᵢ` and `∑ zⁱ Bᵢ`. The coefficients of the metric are the Cauchy products of these
sequences. The correctors are found one after the other, such that the coefficients of the orders
`1, …, n - 1` do not depend on the phase.
-/

namespace SurfaceEmbedding.Expansion

open Set Topology Filter Manifold
open scoped ContDiff Manifold
open RealizationCq (osc)

section Cauchy

/-- The Cauchy product of two sequences of vectors. -/
noncomputable def conv (a b : ℕ → E 4) (r : ℕ) : ℝ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r, inner ℝ (a p.1) (b p.2)

theorem conv_zero (a b : ℕ → E 4) : conv a b 0 = inner ℝ (a 0) (b 0) := by simp [conv]

theorem conv_succ (a b : ℕ → E 4) (k : ℕ) : conv a b (k + 1) =
    ∑ i ∈ Finset.range k, inner ℝ (a (i + 1)) (b (k - i)) + inner ℝ (a 0) (b (k + 1)) +
      inner ℝ (a (k + 1)) (b 0) := by
  rw [conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (inner ℝ (a i) (b j) : ℝ)),
    Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self]
  simp only [Nat.reduceSubDiff, Nat.sub_zero]

variable {a a' b b' : ℕ → E 4} {r : ℕ}

theorem conv_congr (ha : ∀ i ≤ r, a' i = a i) (hb : ∀ i ≤ r, b' i = b i) :
    conv a' b' r = conv a b r := by
  refine Finset.sum_congr rfl fun p hp => ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [ha _ (by omega), hb _ (by omega)]

/-- The change of the Cauchy product when the last members of the sequences change. -/
theorem conv_change (hr : 1 ≤ r) {α β : E 4} (ha : ∀ i < r, a' i = a i) (ha' : a' r = a r + α)
    (hb : ∀ i < r, b' i = b i) (hb' : b' r = b r + β) :
    conv a' b' r = conv a b r + (inner ℝ α (b 0) + inner ℝ (a 0) β) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h1 : ∑ i ∈ Finset.range k, (inner ℝ (a' (i + 1)) (b' (k - i)) : ℝ) =
      ∑ i ∈ Finset.range k, inner ℝ (a (i + 1)) (b (k - i)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have h2 := Finset.mem_range.1 hi
    rw [ha _ (by omega), hb _ (by omega)]
  rw [conv_succ, conv_succ, h1, ha', hb', ha 0 (by omega), hb 0 (by omega), inner_add_right,
    inner_add_left]
  ring

/-- The product of two finite sums of powers of `z`. -/
theorem inner_sum_pow {n : ℕ} (ha : ∀ i, n < i → a i = 0) (hb : ∀ i, n < i → b i = 0) (z : ℝ) :
    inner ℝ (∑ i ∈ Finset.range (n + 1), z ^ i • a i) (∑ i ∈ Finset.range (n + 1), z ^ i • b i) =
      ∑ r ∈ Finset.range (2 * n + 1), z ^ r * conv a b r := by
  have h1 : (inner ℝ (∑ i ∈ Finset.range (n + 1), z ^ i • a i)
      (∑ i ∈ Finset.range (n + 1), z ^ i • b i) : ℝ) =
      ∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), z ^ (p.1 + p.2) * inner ℝ (a p.1) (b p.2) := by
    rw [sum_inner, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, pow_add]
    ring
  have h2 : ∀ p ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1), p.1 + p.2 ∈ Finset.range (2 * n + 1) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  rw [h1, ← Finset.sum_fiberwise_of_maps_to h2]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [conv, Finset.mul_sum]
  refine Finset.sum_subset_zero_on_sdiff (fun p hp => ?_) (fun p hp => ?_) fun p hp => ?_
  · exact Finset.HasAntidiagonal.mem_antidiagonal.2 (Finset.mem_filter.1 hp).2
  · have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_sdiff.1 hp).1
    have h4 := (Finset.mem_sdiff.1 hp).2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at h4
    have h5 : n < p.1 ∨ n < p.2 := by
      by_contra h6
      exact h4 ⟨by omega, by omega⟩ h3
    rcases h5 with h5 | h5
    · rw [ha _ h5, inner_zero_left, mul_zero]
    · rw [hb _ h5, inner_zero_right, mul_zero]
  · rw [(Finset.mem_filter.1 hp).2]

end Cauchy

section Sequences

/-- The coefficients of the derivative in `x` of the fast map. -/
noncomputable def qA (u : ℕ → Qty (E 4)) : ℕ → Qty (E 4)
  | 0 => fun G x θ => pdv 0 G x + Dθ (u 0) G x θ
  | i + 1 => fun G x θ => Dq 0 (u i) G x θ + Dθ (u (i + 1)) G x θ

/-- The coefficients of the derivative in `y` of the fast map. -/
noncomputable def qB (u : ℕ → Qty (E 4)) : ℕ → Qty (E 4)
  | 0 => qY
  | i + 1 => Dq 1 (u i)

/-- The Cauchy product of two sequences of quantities. -/
noncomputable def qconv (f g : ℕ → Qty (E 4)) (r : ℕ) : Qty ℝ := fun G x θ =>
  conv (fun i => f i G x θ) (fun i => g i G x θ) r

section

variable {f f' g g' : ℕ → Qty (E 4)} {r : ℕ}

theorem qconv_congr (hf : ∀ i ≤ r, f' i = f i) (hg : ∀ i ≤ r, g' i = g i) :
    qconv f' g' r = qconv f g r := by
  funext G x θ
  exact conv_congr (fun i hi => congrArg (fun q : Qty (E 4) => q G x θ) (hf i hi))
    fun i hi => congrArg (fun q : Qty (E 4) => q G x θ) (hg i hi)

theorem qconv_change (hr : 1 ≤ r) {G : E 2 → E 4} {x : E 2} {θ : ℝ} {α β : E 4}
    (hf : ∀ i < r, f' i = f i) (hf' : f' r G x θ = f r G x θ + α) (hg : ∀ i < r, g' i = g i)
    (hg' : g' r G x θ = g r G x θ + β) : qconv f' g' r G x θ = qconv f g r G x θ +
      (inner ℝ α (g 0 G x θ) + inner ℝ (f 0 G x θ) β) :=
  conv_change (a := fun i => f i G x θ) (a' := fun i => f' i G x θ) (b := fun i => g i G x θ)
    (b' := fun i => g' i G x θ) hr (fun i hi => congrArg (fun q : Qty (E 4) => q G x θ) (hf i hi)) hf'
    (fun i hi => congrArg (fun q : Qty (E 4) => q G x θ) (hg i hi)) hg'

end

variable {N : Set PosJet} {Z : Set (E 2)} {u : ℕ → Qty (E 4)}

theorem isOp_qA_zero (hN : IsOpen N) (hZ : Coef.Thick N Z) (h : ∀ i, IsOp N Z (u i)) :
    IsOp N ∅ (qA u 0) :=
  .add (.of_jet (contDiff_jet_comp 0).contDiffOn) (((h 0).dθ hN hZ).mono (empty_subset _))

theorem isOp_qA (hN : IsOpen N) (hZ : Coef.Thick N Z) (h : ∀ i, IsOp N Z (u i)) (i : ℕ) (hi : 1 ≤ i) :
    IsOp N Z (qA u i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact ((h k).dq hN hZ 0).add ((h (k + 1)).dθ hN hZ)

theorem isOp_qB (hN : IsOpen N) (hZ : Coef.Thick N Z) (h : ∀ i, IsOp N Z (u i)) (i : ℕ) (hi : 1 ≤ i) :
    IsOp N Z (qB u i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact (h k).dq hN hZ 1

theorem isOp_qconv {f g : ℕ → Qty (E 4)} (hf₀ : IsOp N ∅ (f 0)) (hf : ∀ i, 1 ≤ i → IsOp N Z (f i))
    (hg₀ : IsOp N ∅ (g 0)) (hg : ∀ i, 1 ≤ i → IsOp N Z (g i)) {r : ℕ} (hr : 1 ≤ r) :
    IsOp N Z (qconv f g r) := by
  have hf' : ∀ i, IsOp N ∅ (f i) := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hf₀
    · exact (hf i hi).mono (empty_subset _)
  have hg' : ∀ i, IsOp N ∅ (g i) := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hg₀
    · exact (hg i hi).mono (empty_subset _)
  refine IsOp.sum (Finset.HasAntidiagonal.antidiagonal r)
    (f := fun p : ℕ × ℕ => fun G x θ => (inner ℝ (f p.1 G x θ) (g p.2 G x θ) : ℝ)) fun p hp => ?_
  have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rcases Nat.eq_zero_or_pos p.1 with h2 | h2
  · exact ((hf' p.1).inner (hg p.2 (by omega))).mono (by simp)
  · exact ((hf p.1 h2).inner (hg' p.2)).mono (by simp)

theorem qA_eq_zero {n : ℕ} (hu : ∀ i, n ≤ i → u i = fun _ _ _ => 0) (G : E 2 → E 4) (x : E 2) (θ : ℝ)
    (i : ℕ) (hi : n < i) : qA u i G x θ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hi)
  change Dq 0 (u k) G x θ + Dθ (u (k + 1)) G x θ = 0
  rw [hu k (by omega), hu (k + 1) (by omega), Dq_zero, Dθ_zero, add_zero]

theorem qB_eq_zero {n : ℕ} (hu : ∀ i, n ≤ i → u i = fun _ _ _ => 0) (G : E 2 → E 4) (x : E 2) (θ : ℝ)
    (i : ℕ) (hi : n < i) : qB u i G x θ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hi)
  change Dq 1 (u k) G x θ = 0
  rw [hu k (by omega), Dq_zero]

variable {u' : ℕ → Qty (E 4)} {r : ℕ}

theorem qA_congr (h : ∀ i < r, u' i = u i) (i : ℕ) (hi : i < r) : qA u' i = qA u i := by
  rcases i with _ | k
  · simp only [qA, h 0 (by omega)]
  · simp only [qA, h k (by omega), h (k + 1) hi]

theorem qB_congr (h : ∀ i < r, u' i = u i) (i : ℕ) (hi : i ≤ r) : qB u' i = qB u i := by
  rcases i with _ | k
  · rfl
  · simp only [qB, h k (by omega)]

end Sequences

section Stages

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4} {d : CoordDisk M}
  {a : M → ℝ} (V : VelocityLoop F d a)

/-- The first corrector: the primitive in the phase of `V - v`. -/
noncomputable def firstU : Qty (E 4) := fun G x => prim (osc V (x, jet G x))

/-- The coefficient of order `r` does not depend on the phase. -/
def PhaseFree (N : Set PosJet) (f : Qty ℝ) : Prop := ∀ G x, Good N G x → ∃ c, ∀ θ, f G x θ = c

/-- Correctors `u₀, …, uᵣ₋₁` that remove the phase from the orders below `r`, and from the coefficient of
`dy²` also at the order `r`. -/
structure Stage (r : ℕ) (u : ℕ → Qty (E 4)) : Prop where
  op : ∀ i, IsOp V.N (offDisk d) (u i)
  first : u 0 = firstU V
  zero : ∀ i, r ≤ i → u i = fun _ _ _ => 0
  xx : ∀ s, 1 ≤ s → s < r → PhaseFree V.N (qconv (qA u) (qA u) s)
  xy : ∀ s, 1 ≤ s → s < r → PhaseFree V.N (qconv (qA u) (qB u) s)
  yy : ∀ s, 1 ≤ s → s ≤ r → PhaseFree V.N (qconv (qB u) (qB u) s)

theorem isOp_firstU : IsOp V.N (offDisk d) (firstU V) := .coef ((coef_osc V).prim V.isOpen_N)

variable {G : E 2 → E 4} {x : E 2}

theorem Dθ_firstU (hG : Good V.N G x) (θ : ℝ) : Dθ (firstU V) G x θ = osc V (x, jet G x) θ := by
  have h1 := (hasDerivAt_prim (continuous_osc V hG.mem) θ).deriv
  rw [mean_osc V hG.mem, sub_zero] at h1
  exact h1

theorem inner_firstU (hG : Good V.N G x) (θ : ℝ) : inner ℝ (pdv 1 G x) (firstU V G x θ) = 0 ∧
    inner ℝ (pdv 1 (pdv 1 G) x) (firstU V G x θ) = 0 := by
  have h5 := continuous_osc V hG.mem
  constructor
  · refine (prim_clm (innerSL ℝ (pdv 1 G x)) h5 θ).symm.trans ?_
    rw [← prim_zero (X := ℝ) θ]
    exact congrArg (prim · θ) (funext fun t => (inner_osc_eq_zero V hG.mem t).1)
  · refine (prim_clm (innerSL ℝ (pdv 1 (pdv 1 G) x)) h5 θ).symm.trans ?_
    rw [← prim_zero (X := ℝ) θ]
    exact congrArg (prim · θ) (funext fun t => (inner_osc_eq_zero V hG.mem t).2)

/-- The first corrector does not contribute to the coefficient of `dy²` at the order one. -/
theorem inner_Dq_firstU (hG : Good V.N G x) (θ : ℝ) :
    inner ℝ (pdv 1 G x) (Dq 1 (firstU V) G x θ) = 0 := by
  have h2 := Dq_inner_Y V.isOpen_N (isOp_firstU V) hG θ
  rw [Dq_congr V.isOpen_N (fun G x θ hG => (inner_firstU V hG θ).1) hG, (inner_firstU V hG θ).2,
    Dq_zero] at h2
  linarith

variable {V}

theorem exists_stage_one : ∃ u, Stage V 1 u := by
  refine ⟨fun i => if i = 0 then firstU V else fun _ _ _ => 0, fun i => ?_, rfl, fun i hi => ?_,
    fun s h1 h2 => by omega, fun s h1 h2 => by omega, fun s h1 h2 G x hG => ⟨0, fun θ => ?_⟩⟩
  · by_cases hi : i = 0
    · rw [ite_eq_left hi]
      exact isOp_firstU V
    · rw [ite_eq_right hi]
      exact IsOp.zero
  · exact ite_eq_right (by omega)
  · obtain rfl : s = 1 := by omega
    rw [qconv, conv_succ]
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    change inner ℝ (pdv 1 G x) (Dq 1 (firstU V) G x θ) + inner ℝ (Dq 1 (firstU V) G x θ) (pdv 1 G x) = 0
    rw [real_inner_comm (pdv 1 G x), inner_Dq_firstU V hG, add_zero]

variable {r : ℕ} {u : ℕ → Qty (E 4)}

theorem Stage.qA_zero (h : Stage V r u) (hG : Good V.N G x) (θ : ℝ) : qA u 0 G x θ = qX V G x θ := by
  change pdv 0 G x + Dθ (u 0) G x θ = _
  rw [h.first, Dθ_firstU V hG]
  rfl

variable [IsManifold (𝓡 2) ∞ M]

theorem Stage.next (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (hZ : Coef.Thick V.N (offDisk d)) (hr : 1 ≤ r)
    (h : Stage V r u) : ∃ u', Stage V (r + 1) u' := by
  have hN := V.isOpen_N
  have hA₀ := isOp_qA_zero hN hZ h.op
  have hA := isOp_qA hN hZ h.op
  have hB := isOp_qB hN hZ h.op
  obtain ⟨T, hT, hTc⟩ := exists_step ha hZ (isOp_qconv hA₀ hA hA₀ hA hr)
    (isOp_qconv hA₀ hA isOp_qY hB hr) (isOp_qconv isOp_qY hB isOp_qY hB (Nat.le_add_left 1 r))
  set u' : ℕ → Qty (E 4) := Function.update u r T with hu'
  have h1 : ∀ i < r, u' i = u i := fun i hi => Function.update_of_ne hi.ne _ _
  have h1r : u' r = T := Function.update_self _ _ _
  have h2 := qA_congr h1
  have h3 := qB_congr h1
  have h4 : ∀ G x θ, qA u' r G x θ = qA u r G x θ + Dθ T G x θ := by
    intro G x θ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    change Dq 0 (u' k) G x θ + Dθ (u' (k + 1)) G x θ =
      Dq 0 (u k) G x θ + Dθ (u (k + 1)) G x θ + Dθ T G x θ
    rw [h1 k (by omega), h1r, h.zero (k + 1) le_rfl, Dθ_zero, add_zero]
  have h5 : ∀ G x θ, qB u' (r + 1) G x θ = qB u (r + 1) G x θ + Dq 1 T G x θ := by
    intro G x θ
    change Dq 1 (u' r) G x θ = Dq 1 (u r) G x θ + Dq 1 T G x θ
    rw [h1r, h.zero r le_rfl, Dq_zero, zero_add]
  refine ⟨u', fun i => ?_, (h1 0 (by omega)).trans h.first, fun i hi => ?_, fun s hs hsr => ?_,
    fun s hs hsr => ?_, fun s hs hsr => ?_⟩
  · rcases eq_or_ne i r with rfl | hi
    · rw [h1r]
      exact hT
    · rw [hu', Function.update_of_ne hi]
      exact h.op i
  · rw [hu', Function.update_of_ne (by omega)]
    exact h.zero i (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hsr with hs' | rfl
    · rw [qconv_congr (fun i hi => h2 i (by omega)) fun i hi => h2 i (by omega)]
      exact h.xx s hs hs'
    · intro G x hG
      obtain ⟨c, hc⟩ := (hTc G x hG).1
      refine ⟨c, fun θ => (qconv_change hr h2 (h4 G x θ) h2 (h4 G x θ)).trans ?_⟩
      rw [← hc θ, h.qA_zero hG, real_inner_comm, two_mul]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hsr with hs' | rfl
    · rw [qconv_congr (fun i hi => h2 i (by omega)) fun i hi => h3 i (by omega)]
      exact h.xy s hs hs'
    · intro G x hG
      obtain ⟨c, hc⟩ := (hTc G x hG).2.1
      refine ⟨c, fun θ => (qconv_change (β := 0) hr h2 (h4 G x θ) (fun i hi => h3 i hi.le) ?_).trans ?_⟩
      · rw [h3 s le_rfl, add_zero]
      · rw [← hc θ, inner_zero_right, add_zero, real_inner_comm]
        rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hsr) with hs' | rfl
    · rw [qconv_congr (fun i hi => h3 i (by omega)) fun i hi => h3 i (by omega)]
      exact h.yy s hs (by omega)
    · intro G x hG
      have hc := (hTc G x hG).2.2
      refine ⟨0, fun θ => (qconv_change hs (fun i hi => h3 i (by omega)) (h5 G x θ)
        (fun i hi => h3 i (by omega)) (h5 G x θ)).trans ?_⟩
      rw [← hc θ, real_inner_comm, two_mul]
      rfl

theorem exists_stage (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) (hZ : Coef.Thick V.N (offDisk d)) (n : ℕ)
    (hn : 1 ≤ n) : ∃ u, Stage V n u := by
  induction n, hn using Nat.le_induction with
  | base => exact exists_stage_one
  | succ n hn ih =>
    obtain ⟨u, hu⟩ := ih
    exact hu.next ha hZ hn

end Stages

end SurfaceEmbedding.Expansion
