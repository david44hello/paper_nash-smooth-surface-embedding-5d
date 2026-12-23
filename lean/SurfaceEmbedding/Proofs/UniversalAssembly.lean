-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.OpenAssembly
public import SurfaceEmbedding.Proofs.LowerBound
public import SurfaceEmbedding.Proofs.UniversalAssembly.Glue

@[expose] public section

/-!
# Theorem 1.1 from the propositions

A surface with several components is treated component by component. For the existence of an embedding in `ℝ⁵`
the images of different components lie in disjoint balls. For the approximation on a closed surface they stay
disjoint because the changes are small.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

namespace UniversalAssembly

/-- A connected surface has an isometric embedding into the unit ball of `ℝ⁵`. -/
theorem exists_isoEmb_ball
    (hc : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
      [T2Space M] [SecondCountableTopology M], ClosedApproximation M)
    (h12 : Theorem12.{u}) (h42 : Proposition42Bounded.{u}) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] (g : Met M) : ∃ f : M → E 5, IsoEmb g f ∧ ∀ p, ‖f p‖ < 1 := by
  by_cases hM : CompactSpace M
  · obtain ⟨f, h1, h2⟩ := hc M hM g 5 le_rfl (fun _ => 0) (fun p q => by simp) 1 one_pos
    exact ⟨f, h1, fun p => by simpa using h2 p⟩
  · have hM' := isOpenSurface_of_connected hM
    obtain ⟨f, he, hs, hb, -⟩ := h42 M hM' g
    obtain ⟨C, hC, hfC⟩ := hb.exists_pos_norm_le
    have hc0 : 0 < (1 + 2 * C)⁻¹ := by positivity
    have hc1 : (1 + 2 * C)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    obtain ⟨f', h1, h2, -⟩ := h12 M inferInstance g _ (smEmb_smul he hc0)
      (short_smul hs hc0.le hc1) (Or.inl hM') (fun _ => 1 / 2) continuous_const fun _ => by norm_num
    obtain ⟨L⟩ := exists_linearIsometry_of_le (show 4 ≤ 5 by norm_num)
    refine ⟨L ∘ f', h1.comp_linearIsometry L, fun p => ?_⟩
    have h3 : ‖(1 + 2 * C)⁻¹ • f p‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hc0.le, inv_mul_le_iff₀ (by positivity)]
      linarith [hfC (f p) (mem_range_self p)]
    have h4 := norm_le_norm_add_norm_sub' (f' p) ((1 + 2 * C)⁻¹ • f p)
    rw [← dist_eq_norm] at h4
    rw [Function.comp_apply, L.norm_map]
    linarith [h2 p]

end UniversalAssembly

open UniversalAssembly

/-- Theorem 1.1 (1). -/
theorem closedApproximation (h31 : Proposition31.{u}) (h44 : Proposition44Closed.{u}) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M]
    [SecondCountableTopology M] : ClosedApproximation M := by
  intro hM g m hm f₀ hf₀ ε hε
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ m by omega)
  obtain ⟨F, w, h, hw, hF, -, hFd, hh, hsh, hK⟩ := h44 M g k (by omega) f₀ hf₀ (ε / 2) (half_pos hε)
  have := ChartedSpace.locallyConnectedSpace (E 2) M
  obtain ⟨δ, hδ, hsep⟩ := exists_separation hF.2.continuous hF.2.injective
  have key : ∀ c : ConnectedComponents M, ∃ f : part c → E 4,
      LiftEmb (fun x : part c => w x) f ∧ Iso (restrict h (part c)) f ∧
        ∀ x : part c, dist (f x) (F x) < min (ε / 2) (δ / 2) := by
    intro c
    have := connectedSpace_part c
    have := compactSpace_part c
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨p', hp', hneg⟩ := hK p
    rw [← coe_part] at hp'
    obtain ⟨f, h1, h2, h3, -⟩ := h31 (part (ConnectedComponents.mk p)) (restrict h _)
      (fun x => F x) k (fun x => w x) (smooth_comp_val hw) (liftEmb_comp_val hF)
      (short_comp_val hsh) ⟨⟨p', hp'⟩, (gaussK_restrict h ⟨p', hp'⟩).trans_lt hneg⟩ _
      (lt_min (half_pos hε) (half_pos hδ))
    exact ⟨f, h1, h2, h3⟩
  choose f h1 h2 h3 using key
  have h4 : Iso h (glue mem_part f) := iso_glue eq_of_mem_part h2
  have h5 : ∀ p, dist (glue mem_part f p) (F p) < min (ε / 2) (δ / 2) := fun p =>
    h3 (ConnectedComponents.mk p) ⟨p, mem_part p⟩
  have h6 : Function.Injective fun p => (glue mem_part f p, w p) := by
    intro p p' hpp
    have h7 : glue mem_part f p = glue mem_part f p' := congrArg Prod.fst hpp
    have h8 : w p = w p' := congrArg Prod.snd hpp
    by_cases hc : ConnectedComponents.mk p = ConnectedComponents.mk p'
    · have h9 : p' ∈ part (ConnectedComponents.mk p) := hc ▸ mem_part p'
      have h10 := (h1 (ConnectedComponents.mk p)).2.injective
      rw [← glue_val (hW := mem_part) eq_of_mem_part f] at h10
      exact congrArg Subtype.val (h10 (a₁ := ⟨p, mem_part p⟩) (a₂ := ⟨p', h9⟩) hpp)
    · exfalso
      have h9 := hsep p p' hc
      rw [Prod.dist_eq, h8, dist_self, max_eq_left dist_nonneg] at h9
      have h10 := dist_triangle_left (F p) (F p') (glue mem_part f p)
      have h11 := (h5 p).trans_le (min_le_right _ _)
      have h12 := (h5 p').trans_le (min_le_right _ _)
      rw [← h7] at h12
      linarith
  have h7 : LiftEmb w (glue mem_part f) :=
    ⟨h4.imm, ((h4.1.continuous.prodMk hw.continuous).isClosedEmbedding h6).isEmbedding⟩
  refine ⟨_, isoEmb_join hw h7 h4 hh, fun p => ?_⟩
  have h8 := dist_triangle (join (glue mem_part f p) (w p)) (join (F p) (w p)) (f₀ p)
  rw [dist_join_left] at h8
  linarith [(h5 p).trans_le (min_le_left _ _), hFd p]

/-- Theorem 1.1, first sentence. -/
theorem universalExistence
    (hc : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
      [T2Space M] [SecondCountableTopology M], ClosedApproximation M)
    (h12 : Theorem12.{u}) (h42 : Proposition42Bounded.{u}) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] :
    UniversalExistence M := by
  intro g
  have := ChartedSpace.locallyConnectedSpace (E 2) M
  refine exists_isoEmb_of_parts g fun c => ?_
  have := connectedSpace_part c
  exact exists_isoEmb_ball hc h12 h42 (part c) (restrict g (part c))

/-- Theorem 1.1. -/
theorem theorem11 (h21 : Proposition21.{u}) (h31 : Proposition31.{u}) (h42 : Proposition42Bounded.{u})
    (h44c : Proposition44Closed.{u}) (h44o : Proposition44Open.{u}) (hn0 : NormalOfEulerZero.{u})
    (hno : NormalOfOpen.{u}) (hMassey : MasseyProjectivePlane.{0}) : Theorem11.{u} :=
  ⟨fun M _ _ _ _ _ => ⟨universalExistence (fun M _ _ _ _ _ => closedApproximation h31 h44c M)
      (theorem12 h21 h31 hn0 hno) h42 M,
    closedApproximation h31 h44c M, openApproximation h21 h44o hno M⟩, lowerBound hMassey⟩

end SurfaceEmbedding
