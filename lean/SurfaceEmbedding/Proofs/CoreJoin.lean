-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CoreJoin.Regions

@[expose] public section

/-!
# The second list and the exact corrections

The last step of Proposition 3.1. The relative form of Lemma 2.4 gives a second list of disks for the rest of
the deficit of the metric. Its disks lie near the closure of `{ψ ≠ 0}`. The fixed list and the second list
together have stable strict inequalities (`Joint.eventually_listData`), and Lemmas 2.5 and 2.3 finish the
proof (`ListData.finish`).
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper CoreJoin
open scoped Manifold ContDiff

universe u

/-- The step from the situation of `IsCore` to the exact metric, from Lemmas 2.3 and 2.5, the relative form
of Lemma 2.4 and the smooth right inverse of the fixed list. -/
theorem coreJoin (h23 : Lemma23.{u}) (h24 : Lemma24Rel.{u}) (h25 : Lemma25.{u})
    (hfix : FixedInverse.{u}) : CoreJoin.{u} := by
  classical
  intro M _ _ _ _ _ _ g F n k u P ι _ _ d b ψ h U O hu hF hC ε hε
  have hL := hC.list
  obtain ⟨W, V, ζ, hW, hZW, hWV, hOV, hV, hPV, hζ, hζ0, hζ1, hζU⟩ := exists_regions hC
  obtain ⟨μ, hμ, hμs⟩ := exists_fixed_forms hfix hL hC.isOpen_U hζU
  have hsq : ∀ i, IsSmoothSym ((d i).sq fun q => b i q ^ 2) := fun i => by
    rw [← term_one]
    exact isSmoothSym_term (d i) (hL.smooth_b i) (hL.zero_b i) fun _ _ => contMDiffAt_const
  obtain ⟨N, d', b', lam', hD, hsub, hpos⟩ := h24 M ι d (gam F + ∑ i, (d i).sq fun q => b i q ^ 2) h ψ
    {W, (closure {q | ψ q ≠ 0})ᶜ} hL.position hL.fields
    ((isSmoothSym_gam hF.1.1).add (CoreAssembly.isSmoothSym_sum _ hsq)) (isPos_add_sum hF.1 d b)
    hC.smooth_h hC.pos_h hC.smooth_ψ hC.nonneg_ψ
    (by
      rintro A (rfl | rfl)
      · exact hW
      · exact isClosed_closure.isOpen_compl)
    (by
      rw [sUnion_pair, eq_univ_iff_forall]
      exact fun q => (em (q ∈ closure {q | ψ q ≠ 0})).imp (fun h1 => hZW h1) id)
  have hsubW : ∀ j : {j // Meets ψ d' j}, (d' j).closedDisk ⊆ W := fun j => by
    obtain ⟨A, rfl | rfl, hA⟩ := hsub j
    · exact hA
    · exact absurd (disjoint_left.2 fun q hq => hA hq) j.2
  have hJ : Joint g F n P d b ψ h U O μ (fun j : {j // Meets ψ d' j} => d' j) (fun j => b' j)
      (fun j => lam' j) ζ V :=
    { core := hC
      position := position_concat_part hpos _
      smooth_b := fun j => hD.smooth_b j
      pos_b := fun j => hD.pos_b j
      zero_b := fun j => hD.zero_b j
      smooth_lam := fun j => hD.smooth_lam j
      ell_pos := fun j => hD.ell_pos j
      hess := hess_kept hD
      sum_new := fun T => sum_kept hD
      smooth_μ := hμ
      sum_fixed := hμs
      smooth_ζ := hζ
      nonneg_ζ := hζ0
      one_ζ := hζ1
      new_subset := fun j => (hsubW j).trans (subset_closure.trans hWV)
      disjoint_V := hPV }
  obtain ⟨η, hη⟩ := (hJ.eventually_listData hF.1.1 (O' := O ∩ (closure W)ᶜ) inter_subset_left
    fun j => disjoint_left.2 fun q hq hq' => hq'.2 (subset_closure (hsubW j hq))).exists
  exact hη.finish h23 h25 hu hF hC.finite (subset_compl_iff_disjoint_right.2 hPV) hV.isClosed_compl
    (hC.isOpen_O.inter isClosed_closure.isOpen_compl)
    (subset_inter (compl_subset_comm.1 hOV) (compl_subset_compl.2 hWV)) hC.normal
    (fun q hq => hC.nonzero q hq.1) hε

end SurfaceEmbedding
