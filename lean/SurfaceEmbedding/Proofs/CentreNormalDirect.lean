-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CentreNormalDirect.Quad
public import SurfaceEmbedding.Proofs.CentreNormalDirect.Match
public import SurfaceEmbedding.Proofs.CentreNormalDirect.Move

@[expose] public section

/-!
# The index criterion for the centres

If the normal Euler number is `2 s m` and normal fields with quadratic zeros of sign `s` are given near `m`
disjoint closed disks, then their directions on the disks extend to a unit normal off the centres. The proof
uses no outside fact on normal bundles.
-/

namespace SurfaceEmbedding

open Set Topology Filter Manifold
open scoped ContDiff Manifold

universe u

namespace CentreNormalDirect

open NormalFields

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F s : M → E 4}

theorem isClosed_closedDisk [T2Space M] (D : CoordDisk M) : IsClosed D.closedDisk :=
  ((isCompact_closedBall D.center D.radius).image_of_continuousOn
    (D.round.continuousOn_symm.mono D.closedBall_subset)).isClosed

theorem carrier_mem_nhds (D : CoordDisk M) {p : M} (hp : p ∈ D.carrier) : D.closedDisk ∈ 𝓝 p := by
  have h1 : IsOpen D.carrier := D.round.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (Metric.ball_subset_closedBall.trans D.closedBall_subset)
  exact mem_of_superset (h1.mem_nhds hp) (image_mono Metric.ball_subset_closedBall)

/-- The fields are made equal to the given ones on one disk after the other. -/
theorem exists_all [T2Space M] (hF : Imm F) {m : ℕ} {k : ℤ} {c : Fin m → M} {D : Fin m → CoordDisk M}
    {V : Fin m → Set M} {τ : Fin m → M → E 4}
    (hdis : ∀ i j, i ≠ j → Disjoint (D i).closedDisk (D j).closedDisk)
    (hc : ∀ i, c i ∈ (D i).carrier) (hV : ∀ i, IsOpen (V i)) (hDV : ∀ i, (D i).closedDisk ⊆ V i)
    (hτ : ∀ i, ∀ x ∈ V i, x ≠ c i → Reg F (τ i) x) (hτk : ∀ i, HasIdx F (τ i) (c i) k)
    (hs : ∀ x ∉ range c, Reg F s x) (hsk : ∀ i, HasIdx F s (c i) k) (J : Finset (Fin m)) :
    ∃ s' : M → E 4, (∀ x ∉ range c, Reg F s' x) ∧ (∀ i ∉ J, HasIdx F s' (c i) k) ∧
      ∀ i ∈ J, ∀ q ∈ (D i).closedDisk, q ≠ c i → s' q = τ i q := by
  induction J using Finset.induction_on with
  | empty => exact ⟨s, hs, fun i _ => hsk i, by simp⟩
  | insert i J hi ih =>
    obtain ⟨s₁, h1, h2, h3⟩ := ih
    let N : Set M := V i ∩ (⋃ j ∈ {j | j ≠ i}, (D j).closedDisk)ᶜ
    have hN : IsOpen N := (hV i).inter
      ((toFinite _).isClosed_biUnion fun j _ => isClosed_closedDisk (D j)).isOpen_compl
    have hDN : (D i).closedDisk ⊆ N := fun x hx => ⟨hDV i hx, fun h => by
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hdis j i hj) hxj hx⟩
    have hoff : ∀ j, j ≠ i → (D j).closedDisk ⊆ Nᶜ := fun j hj x hx h =>
      h.2 (mem_iUnion₂.2 ⟨j, hj, hx⟩)
    have hreg : ∀ x ∈ N, x ≠ c i → Reg F s₁ x := by
      intro x hx hxc
      refine h1 x ?_
      rintro ⟨j, rfl⟩
      have hj : j ≠ i := fun h => hxc (by rw [h])
      exact hoff j hj (mem_of_mem_nhds (carrier_mem_nhds (D j) (hc j))) hx
    obtain ⟨s₂, h4, h5, h6⟩ := exists_match hF (D i) hN hDN (hc i)
      (fun x hx hxc => hτ i x hx.1 hxc) hreg (hτk i) (h2 i hi)
    refine ⟨s₂, fun x hx => h5 x (fun h => hx ⟨i, h.symm⟩) (h1 x hx), fun j hj => ?_,
      fun j hj q hq hqc => ?_⟩
    · rw [Finset.mem_insert, not_or] at hj
      refine (h2 j hj.2).congr ?_
      filter_upwards [carrier_mem_nhds (D j) (hc j)] with x hx using h4 (hoff j hj.1 hx)
    · by_cases hji : j = i
      · subst hji
        exact h6 q hq hqc
      · rw [h4 (hoff j hji hq)]
        exact h3 j ((Finset.mem_insert.1 hj).resolve_left hji) q hq hqc

/-- A normal field that is regular on a set gives a unit normal field on this set. -/
theorem isUnitNormalOn_normalize {S : Set M} (h : ∀ p ∈ S, Reg F s p) :
    IsUnitNormalOn F (fun p => ‖s p‖⁻¹ • s p) S := by
  refine ⟨⟨fun p hp => ?_, fun p hp v => ?_⟩, fun p hp => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun v : E 4 => ‖v‖⁻¹ • v) (s p) :=
      ((contDiffAt_norm ℝ (h p hp).ne_zero).inv (norm_ne_zero_iff.2 (h p hp).ne_zero)).smul
        contDiffAt_id
    exact (ContDiffAt.comp_contMDiffAt h1 (h p hp).smooth).contMDiffWithinAt
  · rw [real_inner_smul_right, (h p hp).normal v, mul_zero]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h p hp).ne_zero)]

end CentreNormalDirect

/-- **The index criterion for the centres.** -/
theorem centreNormalDirect : Paper.CentreNormal.{u} := by
  intro M _ _ _ _ _ _ _ F s m c D V τ hF hs ⟨σ, hσ, hfin, hz, hsum⟩ hdis hloc
  have h1 := NormalFields.St.start hF isOpen_univ
    (fun p hp => ⟨hσ.1.contMDiffAt univ_mem, hσ.2 p hp⟩) fun p _ => hz p
  have h2 : {p | p ∈ univ ∧ σ p = 0} = {p | σ p = 0} := by simp
  rw [h2] at h1
  have hmem : ∀ i, c i ∈ (D i).closedDisk := fun i =>
    mem_of_mem_nhds (CentreNormalDirect.carrier_mem_nhds (D i) (hloc i).1)
  have hc : Function.Injective c := fun i j hij => by
    by_contra h
    exact disjoint_left.1 (hdis i j h) (hmem i) (hij ▸ hmem j)
  obtain ⟨s₀, hs₀, hs₀k⟩ := CentreNormalDirect.exists_prescribed (k := 2 * s) hF h1 hc
    (by rw [← finsum_mem_def, hsum])
  have hτ : ∀ i, ∀ x ∈ V i, ContMDiffAt (𝓡 2) (𝓡 4) ∞ (τ i) x ∧
      ∀ v : TangentSpace (𝓡 2) x, inner ℝ (dmap F x v) (τ i x) = 0 := fun i x hx =>
    ⟨(hloc i).2.2.2.1.1.contMDiffAt ((hloc i).2.1.mem_nhds hx), (hloc i).2.2.2.1.2 x hx⟩
  obtain ⟨s₁, hs₁, -, hs₁τ⟩ := CentreNormalDirect.exists_all hF hdis (fun i => (hloc i).1)
    (fun i => (hloc i).2.1) (fun i => (hloc i).2.2.1)
    (fun i x hx hxc => ⟨(hτ i x hx).1, (hτ i x hx).2, (hloc i).2.2.2.2.1 x hx hxc⟩)
    (fun i => CentreNormalDirect.hasIdx_quad hF hs (by
      filter_upwards [(hloc i).2.1.mem_nhds ((hloc i).2.2.1 (hmem i))] with x hx using hτ i x hx)
      (hloc i).2.2.2.2.2) hs₀ hs₀k Finset.univ
  refine ⟨_, CentreNormalDirect.isUnitNormalOn_normalize hs₁, fun i q hq hqc => ?_⟩
  simp only [hs₁τ i (Finset.mem_univ i) q hq hqc]

end SurfaceEmbedding
