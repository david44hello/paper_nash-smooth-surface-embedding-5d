-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Expansion.Recursion
public import SurfaceEmbedding.Proofs.RealizationCq.FastTerms

@[expose] public section

/-!
# The metric of the fast map in coordinates

For the correctors of the recursion the first derivatives of `H = G + ∑ zⁱ⁺¹ uᵢ(G; x/z)` have the products
`⟨Hᵢ, Hⱼ⟩ = a² δᵢ₀ δⱼ₀ + ⟨Gᵢ, Gⱼ⟩ + ∑ zʳ mᵣ`, and `mᵣ` does not depend on the phase for `1 ≤ r < n`.
-/

namespace SurfaceEmbedding.Expansion

open Set Topology Filter Manifold
open scoped ContDiff Manifold
open RealizationCq (osc DD DD_one DD_zero Dx Dt pdv_fast pdv_slice hasDerivAt_phase)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4} {d : CoordDisk M}
  {a : M → ℝ} {V : VelocityLoop F d a} {n : ℕ} {u : ℕ → Qty (E 4)} {G : E 2 → E 4} {x : E 2}

section Derivatives

theorem IsOp.Dx_eq {N : Set PosJet} {Z : Set (E 2)} (hN : IsOpen N) {f : Qty (E 4)} (h : IsOp N Z f)
    (hG : Good N G x) (i : Fin 2) (θ : ℝ) : Dx i (fun w : E 2 × ℝ => f G w.1 w.2) (x, θ) = Dq i f G x θ :=
  (pdv_slice (g := fun w : E 2 × ℝ => f G w.1 w.2)
    ((h.contDiffAt hN hG θ).differentiableAt (by simp)) i).symm

theorem IsOp.Dt_eq {N : Set PosJet} {Z : Set (E 2)} (hN : IsOpen N) {f : Qty (E 4)} (h : IsOp N Z f)
    (hG : Good N G x) (θ : ℝ) : Dt (fun w : E 2 × ℝ => f G w.1 w.2) (x, θ) = Dθ f G x θ :=
  (hasDerivAt_phase (g := fun w : E 2 × ℝ => f G w.1 w.2)
    ((h.contDiffAt hN hG θ).differentiableAt (by simp))).deriv.symm

/-- The first derivatives of the fast map. -/
theorem Stage.pdv_fastMap (hu : Stage V n u) (hG : Good V.N G x) {z : ℝ} (hz : z ≠ 0) {H : E 2 → E 4}
    (hH : ∀ᶠ y in 𝓝 x, H y = G y + ∑ i ∈ Finset.range n, z ^ (i + 1) • u i G y (y 0 / z)) :
    pdv 0 H x = ∑ i ∈ Finset.range (n + 1), z ^ i • qA u i G x (x 0 / z) ∧
      pdv 1 H x = ∑ i ∈ Finset.range (n + 1), z ^ i • qB u i G x (x 0 / z) := by
  have hN := V.isOpen_N
  obtain ⟨W, hWs, hW, hxW⟩ := eventually_nhds_iff.1 (hH.and (hG.eventually hN))
  have h1 := pdv_fast hW (H := H) (G := G) (S := Finset.range n) (c := fun i => z ^ (i + 1))
    (g := fun i w => u i G w.1 w.2) (z := z) (fun y hy => (hWs y hy).1)
    (fun y hy => (hWs y hy).2.contDiffAt.differentiableAt (by simp))
    fun i _ y hy => ((hu.op i).contDiffAt hN (hWs y hy).2 _).differentiableAt (by simp)
  constructor
  · rw [h1 0 x hxW]
    have h2 : ∀ i, z ^ (i + 1) • DD 0 z (fun w : E 2 × ℝ => u i G w.1 w.2) (x, x 0 / z) =
        z ^ (i + 1) • Dq 0 (u i) G x (x 0 / z) + z ^ i • Dθ (u i) G x (x 0 / z) := by
      intro i
      rw [DD_zero, (hu.op i).Dx_eq hN hG, (hu.op i).Dt_eq hN hG, smul_add, smul_smul, pow_succ,
        mul_assoc, mul_inv_cancel₀ hz, mul_one]
    have h3 : ∑ i ∈ Finset.range (n + 1), z ^ i • Dθ (u i) G x (x 0 / z) =
        ∑ i ∈ Finset.range n, z ^ i • Dθ (u i) G x (x 0 / z) := by
      rw [Finset.sum_range_succ, hu.zero n le_rfl, Dθ_zero, smul_zero, add_zero]
    simp only [h2]
    rw [Finset.sum_add_distrib, ← h3, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [qA, smul_add, Finset.sum_add_distrib, pow_zero, one_smul]
    abel
  · rw [h1 1 x hxW, Finset.sum_range_succ']
    simp only [DD_one, (hu.op _).Dx_eq hN hG, qB, pow_zero, one_smul]
    rw [add_comm]
    rfl

end Derivatives

section Leading

variable (V)

theorem inner_qX_qX (hG : Good V.N G x) (θ : ℝ) : inner ℝ (qX V G x θ) (qX V G x θ) =
    a (d.coord.symm x) ^ 2 + inner ℝ (pdv 0 G x) (pdv 0 G x) := by
  set j : PosJet := (x, jet G x) with hj
  have hjN : j ∈ V.N := hG.mem
  have hv : loopMean j ∈ loopPlane j := Submodule.starProjection_apply_mem _ _
  have hw : osc V j θ ∈ loopPlane j := sub_mem (V.mem_plane j hjN θ) hv
  have h1 : inner ℝ (pdv 0 G x + osc V j θ) (osc V j θ) = inner ℝ (V.V j θ) (osc V j θ) :=
    inner_lead_eq V hw θ
  have h2 := V.norm_sq j hjN θ
  have h3 : (inner ℝ (osc V j θ) (osc V j θ) : ℝ) = inner ℝ (V.V j θ) (V.V j θ) -
      2 * inner ℝ (V.V j θ) (loopMean j) + inner ℝ (loopMean j) (loopMean j) := by
    rw [osc, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (V.V j θ) (loopMean j)]
    ring
  have h4 : (inner ℝ (V.V j θ) (osc V j θ) : ℝ) = inner ℝ (V.V j θ) (V.V j θ) -
      inner ℝ (V.V j θ) (loopMean j) := by rw [osc, inner_sub_right]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at h2
  change _ = _ + a (d.coord.symm x) ^ 2 at h2
  change inner ℝ (pdv 0 G x + osc V j θ) (pdv 0 G x + osc V j θ) = _
  rw [inner_add_left] at h1
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (osc V j θ) (pdv 0 G x)] at *
  linarith

theorem inner_qX_qY (hG : Good V.N G x) (θ : ℝ) :
    inner ℝ (qX V G x θ) (qY G x θ) = inner ℝ (pdv 0 G x) (pdv 1 G x) := by
  have h1 := (inner_osc_eq_zero V hG.mem θ).1
  rw [real_inner_comm] at h1
  change inner ℝ (pdv 0 G x + osc V (x, jet G x) θ) (pdv 1 G x) = _
  rw [inner_add_left]
  exact (congrArg (_ + ·) h1).trans (add_zero _)

end Leading

section Metric

/-- A sum over the orders `0, …, 2n`, split at `1` and `n`. -/
theorem sum_split (hn : 1 ≤ n) (c : ℕ → ℝ) : ∑ r ∈ Finset.range (2 * n + 1), c r =
    c 0 + ∑ r ∈ Finset.Icc 1 (n - 1), c r + ∑ r ∈ Finset.Icc n (2 * n), c r := by
  have h1 : Finset.Icc 1 (n - 1) = Finset.Ico 1 n := by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have h2 : Finset.Icc n (2 * n) = Finset.Ico n (2 * n + 1) := by
    ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [h1, h2, add_assoc, Finset.sum_Ico_consecutive _ hn (by omega), Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega)]

theorem expand_entry (hn : 1 ≤ n) {f g : ℕ → Qty (E 4)} (hf : ∀ θ i, n < i → f i G x θ = 0)
    (hg : ∀ θ i, n < i → g i G x θ = 0)
    (hc : ∀ s, 1 ≤ s → s < n → ∃ c, ∀ θ, qconv f g s G x θ = c) (z θ : ℝ) :
    inner ℝ (∑ i ∈ Finset.range (n + 1), z ^ i • f i G x θ)
        (∑ i ∈ Finset.range (n + 1), z ^ i • g i G x θ) =
      inner ℝ (f 0 G x θ) (g 0 G x θ) + ∑ r ∈ Finset.Icc 1 (n - 1), z ^ r * qconv f g r G x 0 +
        ∑ r ∈ Finset.Icc n (2 * n), z ^ r * qconv f g r G x θ := by
  rw [inner_sum_pow (a := fun i => f i G x θ) (b := fun i => g i G x θ) (hf θ) (hg θ), sum_split hn,
    conv_zero, pow_zero, one_mul]
  refine congrArg (fun t => _ + t + _) (Finset.sum_congr rfl fun r hr => ?_)
  have h1 := Finset.mem_Icc.1 hr
  obtain ⟨c, h2⟩ := hc r h1.1 (by omega)
  rw [h2 0, ← h2 θ]
  rfl

/-- The matrix with the entries `p`, `q`, `s` in the places `xx`, `xy`, `yy`. -/
def symMat (p q s : ℝ) : Fin 2 → Fin 2 → ℝ := ![![p, q], ![q, s]]

/-- The coefficient of the order `r` of the metric of the fast map. -/
noncomputable def qMet (u : ℕ → Qty (E 4)) (r : ℕ) : Qty (Fin 2 → Fin 2 → ℝ) := fun G x θ =>
  symMat (qconv (qA u) (qA u) r G x θ) (qconv (qA u) (qB u) r G x θ) (qconv (qB u) (qB u) r G x θ)

/-- The matrix of the metric of the fast map. -/
theorem Stage.metric (hu : Stage V n u) (hn : 1 ≤ n) (hG : Good V.N G x) {z : ℝ} (hz : z ≠ 0)
    {H : E 2 → E 4}
    (hH : ∀ᶠ y in 𝓝 x, H y = G y + ∑ i ∈ Finset.range n, z ^ (i + 1) • u i G y (y 0 / z))
    (i j : Fin 2) : inner ℝ (pdv i H x) (pdv j H x) =
      symMat (a (d.coord.symm x) ^ 2) 0 0 i j + inner ℝ (pdv i G x) (pdv j G x) +
        ∑ r ∈ Finset.Icc 1 (n - 1), z ^ r * qMet u r G x 0 i j +
        ∑ r ∈ Finset.Icc n (2 * n), z ^ r * qMet u r G x (x 0 / z) i j := by
  obtain ⟨h0, h1⟩ := hu.pdv_fastMap hG hz hH
  have hA := fun θ => qA_eq_zero hu.zero G x θ
  have hB := fun θ => qB_eq_zero hu.zero G x θ
  have hxy := expand_entry hn hA hB (fun s h1 h2 => hu.xy s h1 h2 G x hG) z (x 0 / z)
  rw [hu.qA_zero hG] at hxy
  replace hxy := hxy.trans (congrArg (fun t => t + _ + _) (inner_qX_qY V hG _))
  fin_cases i <;> fin_cases j
  · have h2 := expand_entry hn hA hA (fun s h1 h2 => hu.xx s h1 h2 G x hG) z (x 0 / z)
    rw [hu.qA_zero hG, inner_qX_qX V hG] at h2
    change inner ℝ (pdv 0 H x) (pdv 0 H x) = _
    rw [h0, h2]
    rfl
  · change inner ℝ (pdv 0 H x) (pdv 1 H x) = 0 + _ + _ + _
    rw [h0, h1, hxy, zero_add]
    rfl
  · change inner ℝ (pdv 1 H x) (pdv 0 H x) = 0 + inner ℝ (pdv 1 G x) (pdv 0 G x) + _ + _
    rw [h0, h1, real_inner_comm, hxy, zero_add, real_inner_comm (pdv 0 G x) (pdv 1 G x)]
    rfl
  · have h2 := expand_entry hn hB hB (fun s h1 h2 => hu.yy s h1 h2.le G x hG) z (x 0 / z)
    change inner ℝ (pdv 1 H x) (pdv 1 H x) = 0 + inner ℝ (pdv 1 G x) (pdv 1 G x) + _ + _
    rw [h1, h2, zero_add]
    rfl

end Metric

section Operators

theorem symMat_eq (p q s : ℝ) : symMat p q s =
    p • symMat 1 0 0 + (q • symMat 0 1 0 + s • symMat 0 0 1) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [symMat]

variable {N : Set PosJet} {Z : Set (E 2)}

theorem isOp_symMat {p q s : Qty ℝ} (hp : IsOp N Z p) (hq : IsOp N Z q) (hs : IsOp N Z s) :
    IsOp N Z fun G x θ => symMat (p G x θ) (q G x θ) (s G x θ) := by
  simp only [symMat_eq (p _ _ _)]
  exact (hp.clm (ContinuousLinearMap.toSpanSingleton ℝ _)).add
    ((hq.clm (ContinuousLinearMap.toSpanSingleton ℝ _)).add
      (hs.clm (ContinuousLinearMap.toSpanSingleton ℝ _)))

theorem isOp_qMet (hN : IsOpen N) (hZ : Coef.Thick N Z) (h : ∀ i, IsOp N Z (u i)) {r : ℕ}
    (hr : 1 ≤ r) : IsOp N Z (qMet u r) := by
  have hA₀ := isOp_qA_zero hN hZ h
  have hA := isOp_qA hN hZ h
  have hB := isOp_qB hN hZ h
  exact isOp_symMat (isOp_qconv hA₀ hA hA₀ hA hr) (isOp_qconv hA₀ hA isOp_qY hB hr)
    (isOp_qconv isOp_qY hB isOp_qY hB hr)

/-- The symmetric part of a matrix. -/
noncomputable def symL : (Fin 2 → Fin 2 → ℝ) →L[ℝ] (Fin 2 → Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m i k => (m i k + m k i) / 2
      map_add' := fun m m' => by
        funext i k
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c m => by
        funext i k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

theorem symL_apply (m : Fin 2 → Fin 2 → ℝ) (i k : Fin 2) : symL m i k = (m i k + m k i) / 2 := rfl

theorem symL_symMat (p q s : ℝ) : symL (symMat p q s) = symMat p q s := by
  funext i k
  rw [symL_apply]
  fin_cases i <;> fin_cases k <;> simp [symMat]

/-- A quantity with values in the symmetric matrices is given by an operator with symmetric
coefficients. -/
theorem exists_jetOp_sym {f : Qty (Fin 2 → Fin 2 → ℝ)} (h : IsOp N (offDisk d) f)
    (hf : ∀ G x θ, symL (f G x θ) = f G x θ) :
    ∃ A : JetOp d N (Fin 2 → Fin 2 → ℝ), A.IsSym ∧ ∀ G x θ, Good N G x → A.eval G x θ = f G x θ := by
  obtain ⟨A, hA⟩ := h.exists_jetOp
  refine ⟨clmOp symL A, fun t ht j hj θ i k => ?_, fun G x θ hG => ?_⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
    change symL _ i k = symL _ k i
    rw [symL_apply, symL_apply, add_comm]
  · rw [eval_clm, hA G x θ hG, hf]

end Operators

end SurfaceEmbedding.Expansion
