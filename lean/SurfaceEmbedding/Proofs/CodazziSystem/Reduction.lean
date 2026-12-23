-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CodazziSystem.Parametric
public import SurfaceEmbedding.Proofs.CodazziSystem.Coefficients

@[expose] public section

/-!
# The Codazzi system in diagonal variables

With `q = √(-K det G)`, `L = 2q / (u₀ - u₁)` and `P = q (u₀ + u₁) / (u₀ - u₁)` the third function is
`N = (P² - q²) / L = 2q u₀u₁ / (u₀ - u₁)`, and the Codazzi equations become the diagonal system.
-/

namespace SurfaceEmbedding.CodazziSystem

open Set Topology Filter
open scoped ContDiff

/-- The right side `f₁ / L` of the first Codazzi equation. -/
noncomputable def rhsOne (c : Fin 9 → ℝ) (a b : ℝ) : ℝ := c 2 + (a + b) / 2 * (c 3 - c 4) - a * b * c 5

/-- The right side `f₂ / L` of the second Codazzi equation. -/
noncomputable def rhsTwo (c : Fin 9 → ℝ) (a b : ℝ) : ℝ := c 6 + (a + b) / 2 * (c 7 - c 2) - a * b * c 3

/-- The lower order terms of the diagonal system. -/
noncomputable def lower (z : (Fin 9 → ℝ) × E 2) : E 2 :=
  WithLp.toLp 2 ![(z.1 0 - z.2 0 * z.1 1) * (z.2 0 - z.2 1) + rhsTwo z.1 (z.2 0) (z.2 1) -
      z.2 0 * rhsOne z.1 (z.2 0) (z.2 1),
    (-z.1 0 + z.2 1 * z.1 1) * (z.2 0 - z.2 1) + rhsTwo z.1 (z.2 0) (z.2 1) -
      z.2 1 * rhsOne z.1 (z.2 0) (z.2 1)]

theorem contDiff_lower : ContDiff ℝ ∞ lower := by
  have hc (k : Fin 9) : ContDiff ℝ ∞ fun z : (Fin 9 → ℝ) × E 2 => z.1 k :=
    contDiff_pi.1 (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : (Fin 9 → ℝ) × E 2 → Fin 9 → ℝ)) k
  have hv (i : Fin 2) : ContDiff ℝ ∞ fun z : (Fin 9 → ℝ) × E 2 => z.2 i := (contDiff_coord i).comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun z : (Fin 9 → ℝ) × E 2 => rhsOne z.1 (z.2 0) (z.2 1) :=
    ((hc 2).add ((((hv 0).add (hv 1)).div_const 2).mul ((hc 3).sub (hc 4)))).sub (((hv 0).mul (hv 1)).mul (hc 5))
  have h2 : ContDiff ℝ ∞ fun z : (Fin 9 → ℝ) × E 2 => rhsTwo z.1 (z.2 0) (z.2 1) :=
    ((hc 6).add ((((hv 0).add (hv 1)).div_const 2).mul ((hc 7).sub (hc 2)))).sub (((hv 0).mul (hv 1)).mul (hc 3))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact ((((hc 0).sub ((hv 0).mul (hc 1))).mul ((hv 0).sub (hv 1))).add h2).sub ((hv 0).mul h1)
  · exact ((((hc 0).neg.add ((hv 1).mul (hc 1))).mul ((hv 0).sub (hv 1))).add h2).sub ((hv 1).mul h1)

/-- The data of the diagonal system for `L = κ` and `P = 0`. -/
noncomputable def dataG (κ : ℝ) (c : Fin 9 → ℝ) : E 2 := WithLp.toLp 2 ![c 8 / κ, -(c 8 / κ)]

theorem contDiff_dataG (κ : ℝ) : ContDiff ℝ ∞ (dataG κ) := by
  have h : ContDiff ℝ ∞ fun c : Fin 9 → ℝ => c 8 / κ :=
    (contDiff_pi.1 (contDiff_id : ContDiff ℝ ∞ (id : (Fin 9 → ℝ) → Fin 9 → ℝ)) 8).div_const κ
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [h, h.neg]

/-- The quotient rule for partial derivatives. -/
theorem pd_div {f g : E 2 → ℝ} {x : E 2} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (h0 : g x ≠ 0) (i : Fin 2) :
    pd i (fun y => f y / g y) x = (pd i f x * g x - f x * pd i g x) / g x ^ 2 := by
  have hline (k : E 2 → ℝ) (hk : DifferentiableAt ℝ k x) :
      HasDerivAt (fun s : ℝ => k (x + s • e i)) (pd i k x) 0 := hk.hasFDerivAt.hasLineDerivAt (e i)
  have hd : DifferentiableAt ℝ (fun y => f y / g y) x := by
    simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv h0)
  refine fderiv_eq_of_line hd ?_
  have h1 := (hline f hf).fun_div (hline g hg) (by simpa using h0)
  simpa using h1

/-- The diagonal equations at a point imply the Codazzi equations. -/
theorem codazzi_algebra {q a b qs qt as at' bs bt g001 g101 g000 g100 g011 g111 : ℝ} (hq : 0 < q)
    (hab : 0 < a - b) {c : Fin 9 → ℝ}
    (hc : c = ![qt / (2 * q), qs / (2 * q), g001, g101, g000, g100, g011, g111, q])
    (ha : at' = b * as + ((c 0 - a * c 1) * (a - b) + rhsTwo c a b - a * rhsOne c a b))
    (hb : bt = a * bs + ((-c 0 + b * c 1) * (a - b) + rhsTwo c a b - b * rhsOne c a b)) :
    (2 * qt * (a - b) - 2 * q * (at' - bt)) / (a - b) ^ 2 -
        ((qs * (a + b) + q * (as + bs)) * (a - b) - q * (a + b) * (as - bs)) / (a - b) ^ 2 =
      2 * q / (a - b) * g001 + q * (a + b) / (a - b) * (g101 - g000) - 2 * q * (a * b) / (a - b) * g100 ∧
    ((qt * (a + b) + q * (at' + bt)) * (a - b) - q * (a + b) * (at' - bt)) / (a - b) ^ 2 -
        ((2 * qs * (a * b) + 2 * q * (as * b + a * bs)) * (a - b) - 2 * q * (a * b) * (as - bs)) /
          (a - b) ^ 2 =
      2 * q / (a - b) * g011 + q * (a + b) / (a - b) * (g111 - g001) - 2 * q * (a * b) / (a - b) * g101 := by
  have h0 : c 0 = qt / (2 * q) := by rw [hc]; rfl
  have h1 : c 1 = qs / (2 * q) := by rw [hc]; rfl
  have h2 : c 2 = g001 := by rw [hc]; rfl
  have h3 : c 3 = g101 := by rw [hc]; rfl
  have h4 : c 4 = g000 := by rw [hc]; rfl
  have h5 : c 5 = g100 := by rw [hc]; rfl
  have h6 : c 6 = g011 := by rw [hc]; rfl
  have h7 : c 7 = g111 := by rw [hc]; rfl
  simp only [rhsOne, rhsTwo, h0, h1, h2, h3, h4, h5, h6, h7] at ha hb
  have hq' : q ≠ 0 := hq.ne'
  have hab' : a - b ≠ 0 := hab.ne'
  rw [ha, hb]
  constructor
  · field_simp
    ring
  · field_simp
    ring

end SurfaceEmbedding.CodazziSystem
