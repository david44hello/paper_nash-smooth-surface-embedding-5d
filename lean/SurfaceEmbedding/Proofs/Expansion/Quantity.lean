-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Expansion
public import SurfaceEmbedding.Proofs.Expansion.Coef

@[expose] public section

/-!
# Quantities that are given by operators

A quantity depends on a map `G`, a point and a phase. It is *given by an operator* if, at the points where `G` is
smooth and its 2-jet is in `N`, it is a finite sum of products of higher partial derivatives of `G` with a
coefficient of the 2-jet and the phase. This class is closed under sums, products, means and primitives.
-/

namespace SurfaceEmbedding.Expansion

open Set Topology Filter Manifold
open scoped ContDiff

/-- Quantities that depend on a map, a point and a phase. -/
abbrev Qty (X : Type*) := (E 2 → E 4) → E 2 → ℝ → X

/-- The map is smooth near the point, and its 2-jet is in `N`. -/
structure Good (N : Set PosJet) (G : E 2 → E 4) (x : E 2) : Prop where
  smooth : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ G y
  mem : (x, jet G x) ∈ N

section Smooth

theorem contDiffAt_pdv {n : ℕ} {G : E 2 → E n} {x : E 2} (h : ContDiffAt ℝ ∞ G x) (i : Fin 2) :
    ContDiffAt ℝ ∞ (pdv i G) x := (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem contDiffAt_pdvs {n : ℕ} {G : E 2 → E n} {x : E 2} (h : ContDiffAt ℝ ∞ G x) (l : List (Fin 2)) :
    ContDiffAt ℝ ∞ (pdvs l G) x := by
  induction l with
  | nil => exact h
  | cons i l ih => exact contDiffAt_pdv ih i

theorem contDiffAt_jet {G : E 2 → E 4} {x : E 2} (h : ContDiffAt ℝ ∞ G x) :
    ContDiffAt ℝ ∞ (jet G) x := by
  rw [contDiffAt_pi]
  intro k
  fin_cases k
  · exact contDiffAt_pdv h 0
  · exact contDiffAt_pdv h 1
  · exact contDiffAt_pdv (contDiffAt_pdv h 0) 0
  · exact contDiffAt_pdv (contDiffAt_pdv h 1) 0
  · exact contDiffAt_pdv (contDiffAt_pdv h 1) 1

theorem contDiffAt_factor {G : E 2 → E 4} {x : E 2} (h : ContDiffAt ℝ ∞ G x) (f : JetFactor) :
    ContDiffAt ℝ ∞ (f.eval G) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) f.comp).contDiff.contDiffAt.comp x (contDiffAt_pdvs h f.word)

theorem pdv_symm {n : ℕ} {G : E 2 → E n} {x : E 2} (h : ContDiffAt ℝ ∞ G x) (i j : Fin 2) :
    pdv i (pdv j G) x = pdv j (pdv i G) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h2 : ∀ k l : Fin 2, pdv k (pdv l G) x = fderiv ℝ (fderiv ℝ G) x (e k) (e l) := by
    intro k l
    have h3 := fderiv_clm_apply h1 (differentiableAt_const (e l))
    change fderiv ℝ (fun y => fderiv ℝ G y (e l)) x (e k) = _
    rw [h3]
    simp
  rw [h2, h2]
  exact h.isSymmSndFDerivAt (by simp) _ _

variable {N : Set PosJet} {G : E 2 → E 4} {x : E 2}

theorem Good.contDiffAt (h : Good N G x) : ContDiffAt ℝ ∞ G x := h.smooth.self_of_nhds

theorem Good.eventually (hN : IsOpen N) (h : Good N G x) : ∀ᶠ y in 𝓝 x, Good N G y := by
  have h1 : ContinuousAt (fun y => ((y, jet G y) : PosJet)) x :=
    continuousAt_id.prodMk (contDiffAt_jet h.contDiffAt).continuousAt
  filter_upwards [eventually_eventually_nhds.2 h.smooth, h1.preimage_mem_nhds (hN.mem_nhds h.mem)] with y
    h2 h3 using ⟨h2, h3⟩

end Smooth

section Operators

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W] {N : Set PosJet} {Z Z' : Set (E 2)}

/-- Quantities that are given by an operator with coefficients that vanish at the positions in `Z`. -/
inductive IsOp (N : Set PosJet) (Z : Set (E 2)) : Qty X → Prop
  | coef {c : PosJet → ℝ → X} : Coef N Z c → IsOp N Z fun G x θ => c (x, jet G x) θ
  | add {f g : Qty X} : IsOp N Z f → IsOp N Z g → IsOp N Z fun G x θ => f G x θ + g G x θ
  | factor (h : JetFactor) {f : Qty X} : IsOp N Z f → IsOp N Z fun G x θ => h.eval G x • f G x θ
  | congr {f g : Qty X} : (∀ G x θ, Good N G x → f G x θ = g G x θ) → IsOp N Z f → IsOp N Z g

namespace IsOp

variable {f g : Qty X}

theorem mono (h : IsOp N Z f) (hZ : Z' ⊆ Z) : IsOp N Z' f := by
  induction h with
  | coef hc => exact coef (hc.mono hZ)
  | add _ _ ih ih' => exact ih.add ih'
  | factor h _ ih => exact ih.factor h
  | congr he _ ih => exact ih.congr he

theorem zero : IsOp N Z fun _ _ _ => (0 : X) := coef Coef.zero

theorem of_jet {c : PosJet → X} (h : ContDiffOn ℝ ∞ c N) : IsOp N ∅ fun G x _ => c (x, jet G x) :=
  coef (Coef.of_jet h)

theorem clm (L : X →L[ℝ] Y) (h : IsOp N Z f) : IsOp N Z fun G x θ => L (f G x θ) := by
  induction h with
  | coef hc => exact coef (hc.clm L)
  | add _ _ ih ih' => exact (ih.add ih').congr fun G x θ _ => (map_add L _ _).symm
  | factor h _ ih => exact (ih.factor h).congr fun G x θ _ => (map_smul L _ _).symm
  | congr he _ ih => exact ih.congr fun G x θ hG => congrArg L (he G x θ hG)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Qty X} (h : ∀ i ∈ s, IsOp N Z (f i)) :
    IsOp N Z fun G x θ => ∑ i ∈ s, f i G x θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem bilinear_coef (B : X →L[ℝ] Y →L[ℝ] W) {c : PosJet → ℝ → X} (hc : Coef N Z c) {g : Qty Y}
    (h : IsOp N Z' g) : IsOp N (Z ∪ Z') fun G x θ => B (c (x, jet G x) θ) (g G x θ) := by
  induction h with
  | coef hc' => exact coef (hc.bilinear B hc')
  | add _ _ ih ih' => exact (ih.add ih').congr fun G x θ _ => (map_add (B _) _ _).symm
  | factor h _ ih => exact (ih.factor h).congr fun G x θ _ => (map_smul (B _) _ _).symm
  | congr he _ ih => exact ih.congr fun G x θ hG => congrArg (B _) (he G x θ hG)

/-- Products. -/
theorem bilinear (B : X →L[ℝ] Y →L[ℝ] W) {g : Qty Y} (h : IsOp N Z f) (h' : IsOp N Z' g) :
    IsOp N (Z ∪ Z') fun G x θ => B (f G x θ) (g G x θ) := by
  induction h with
  | coef hc => exact bilinear_coef B hc h'
  | add _ _ ih ih' => exact (ih.add ih').congr fun G x θ _ => by rw [map_add, add_apply]
  | factor h _ ih => exact (ih.factor h).congr fun G x θ _ => by rw [map_smul, smul_apply]
  | congr he _ ih => exact ih.congr fun G x θ hG => by rw [he G x θ hG]

theorem inner {f g : Qty (E 4)} (h : IsOp N Z f) (h' : IsOp N Z' g) :
    IsOp N (Z ∪ Z') fun G x θ => (inner ℝ (f G x θ) (g G x θ) : ℝ) := bilinear (innerSL ℝ) h h'

theorem smul {r : Qty ℝ} (h : IsOp N Z r) (h' : IsOp N Z' f) :
    IsOp N (Z ∪ Z') fun G x θ => r G x θ • f G x θ := bilinear (ContinuousLinearMap.lsmul ℝ ℝ) h h'

theorem const_smul (r : ℝ) (h : IsOp N Z f) : IsOp N Z fun G x θ => r • f G x θ :=
  h.clm (r • ContinuousLinearMap.id ℝ X)

theorem neg (h : IsOp N Z f) : IsOp N Z fun G x θ => -f G x θ := h.clm (-ContinuousLinearMap.id ℝ X)

theorem sub (h : IsOp N Z f) (h' : IsOp N Z g) : IsOp N Z fun G x θ => f G x θ - g G x θ :=
  (h.add h'.neg).congr fun _ _ _ _ => (sub_eq_add_neg _ _).symm

/-- Quantities given by operators are smooth in the point and the phase. -/
theorem contDiffAt (hN : IsOpen N) (h : IsOp N Z f) {G : E 2 → E 4} {x : E 2} (hG : Good N G x)
    (θ : ℝ) : ContDiffAt ℝ ∞ (fun w : E 2 × ℝ => f G w.1 w.2) (x, θ) := by
  induction h with
  | coef hc =>
    have h1 := hc.smooth.contDiffAt (x := ((x, jet G x), θ))
      ((hN.prod isOpen_univ).mem_nhds ⟨hG.mem, mem_univ θ⟩)
    exact ContDiffAt.comp (f := fun w : E 2 × ℝ => (((w.1, jet G w.1), w.2) : PosJet × ℝ)) (x, θ) h1
      ((contDiffAt_fst.prodMk ((contDiffAt_jet hG.contDiffAt).comp (x, θ) contDiffAt_fst)).prodMk
        contDiffAt_snd)
  | add _ _ ih ih' => exact ih.add ih'
  | factor h _ ih => exact ((contDiffAt_factor hG.contDiffAt h).comp (x, θ) contDiffAt_fst).smul ih
  | congr he _ ih =>
    refine ih.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds (hG.eventually hN)] with w hw
    exact (he G w.1 w.2 hw).symm

theorem contDiffAt_point (hN : IsOpen N) (h : IsOp N Z f) {G : E 2 → E 4} {x : E 2} (hG : Good N G x)
    (θ : ℝ) : ContDiffAt ℝ ∞ (fun y => f G y θ) x :=
  ContDiffAt.comp (f := fun y : E 2 => (y, θ)) (g := fun w : E 2 × ℝ => f G w.1 w.2) x
    (h.contDiffAt hN hG θ) (by fun_prop)

theorem contDiff_phase (hN : IsOpen N) (h : IsOp N Z f) {G : E 2 → E 4} {x : E 2} (hG : Good N G x) :
    ContDiff ℝ ∞ (f G x) :=
  contDiff_iff_contDiffAt.2 fun θ =>
    ContDiffAt.comp (f := fun t : ℝ => (x, t)) (g := fun w : E 2 × ℝ => f G w.1 w.2) θ
      (h.contDiffAt hN hG θ) (by fun_prop)

theorem continuous (hN : IsOpen N) (h : IsOp N Z f) {G : E 2 → E 4} {x : E 2} (hG : Good N G x) :
    Continuous (f G x) := (h.contDiff_phase hN hG).continuous

theorem vanish (h : IsOp N Z f) {G : E 2 → E 4} {x : E 2} (hG : Good N G x) (hx : x ∈ Z) (θ : ℝ) :
    f G x θ = 0 := by
  induction h with
  | coef hc => exact hc.vanish _ hG.mem hx θ
  | add _ _ ih ih' => exact (congrArg₂ (· + ·) ih ih').trans (add_zero _)
  | factor h _ ih => exact (congrArg (_ • ·) ih).trans (smul_zero _)
  | congr he _ ih => rw [← he G x θ hG, ih]

/-- The mean in the phase. -/
theorem mean (hN : IsOpen N) (h : IsOp N Z f) : IsOp N Z fun G x _ => mean (f G x) := by
  induction h with
  | coef hc => exact coef (hc.mean hN)
  | add h h' ih ih' =>
    exact (ih.add ih').congr fun G x θ hG => (mean_add (h.continuous hN hG) (h'.continuous hN hG)).symm
  | factor h _ ih => exact (ih.factor h).congr fun G x θ _ => (mean_smul _ _).symm
  | congr he _ ih =>
    exact ih.congr fun G x θ hG => congrArg Expansion.mean (funext fun t => he G x t hG)

/-- The primitive in the phase. -/
theorem prim (hN : IsOpen N) (h : IsOp N Z f) : IsOp N Z fun G x => prim (f G x) := by
  induction h with
  | coef hc => exact coef (hc.prim hN)
  | add h h' ih ih' =>
    exact (ih.add ih').congr fun G x θ hG =>
      (prim_add (h.continuous hN hG) (h'.continuous hN hG) θ).symm
  | factor h _ ih => exact (ih.factor h).congr fun G x θ _ => (prim_smul _ _ θ).symm
  | congr he _ ih =>
    exact ih.congr fun G x θ hG => congrArg (Expansion.prim · θ) (funext fun t => he G x t hG)

end IsOp

section JetOp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {d : CoordDisk M}

/-- The positions off the open disk. -/
def offDisk (d : CoordDisk M) : Set (E 2) := {x | d.coord.symm x ∉ d.carrier}

/-- The operator that gives a quantity. -/
theorem IsOp.exists_jetOp {f : Qty X} (h : IsOp N (offDisk d) f) :
    ∃ A : JetOp d N X, ∀ G x θ, Good N G x → A.eval G x θ = f G x θ := by
  induction h with
  | @coef c hc =>
    refine ⟨⟨[⟨c, []⟩], ?_, ?_, ?_⟩, fun G x θ _ => ?_⟩
    · simpa using hc.smooth
    · simpa using hc.periodic
    · intro t ht j hj hx θ
      obtain rfl := List.mem_singleton.1 ht
      exact hc.vanish j hj hx θ
    · simp [JetOp.eval, JetTerm.eval]
  | add _ _ ih ih' =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨B, hB⟩ := ih'
    refine ⟨⟨A.terms ++ B.terms, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩, fun G x θ hG => ?_⟩
    · exact (List.mem_append.1 ht).elim (A.smooth t) (B.smooth t)
    · exact (List.mem_append.1 ht).elim (A.periodic t) (B.periodic t)
    · exact (List.mem_append.1 ht).elim (A.support t) (B.support t)
    · change _ = _ + _
      rw [← hA G x θ hG, ← hB G x θ hG]
      simp [JetOp.eval]
  | factor h _ ih =>
    obtain ⟨A, hA⟩ := ih
    refine ⟨⟨A.terms.map fun t => ⟨t.coeff, h :: t.factors⟩, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_⟩, fun G x θ hG => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      exact A.smooth s hs
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      exact A.periodic s hs
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      exact A.support s hs
    · change _ = _ • _
      rw [← hA G x θ hG, JetOp.eval, JetOp.eval, List.smul_sum, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      simp [JetTerm.eval, mul_smul]
  | congr he _ ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨A, fun G x θ hG => (hA G x θ hG).trans (he G x θ hG)⟩

/-- The composition of an operator with a linear map of the values. -/
def clmOp (L : X →L[ℝ] Y) (A : JetOp d N X) : JetOp d N Y where
  terms := A.terms.map fun t => ⟨fun j θ => L (t.coeff j θ), t.factors⟩
  smooth t ht := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact L.contDiff.comp_contDiffOn (A.smooth s hs)
  periodic t ht j hj θ := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact congrArg L (A.periodic s hs j hj θ)
  support t ht j hj hx θ := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact (congrArg L (A.support s hs j hj hx θ)).trans (map_zero L)

theorem eval_clm (L : X →L[ℝ] Y) (A : JetOp d N X) (G : E 2 → E 4) (x : E 2) (θ : ℝ) :
    (clmOp L A).eval G x θ = L (A.eval G x θ) := by
  rw [JetOp.eval, JetOp.eval, map_list_sum, clmOp, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  simp [JetTerm.eval]

end JetOp

end Operators

end SurfaceEmbedding.Expansion
