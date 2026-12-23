-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.Loops

@[expose] public section

/-!
# Uniform statements from limits along ultrafilters

A property of the pairs `(z, x)` holds for all small `z` and all `x` in a set if it holds eventually along
every ultrafilter on the pairs. On a compact set the points converge along an ultrafilter.
-/

namespace SurfaceEmbedding.CrossingControl

open Set Topology Filter

variable {β : Type*} {p : Filter ℝ} {S : Set β}

theorem eventually_forall_of_ultrafilter {P : ℝ → β → Prop}
    (h : ∀ 𝒰 : Ultrafilter (ℝ × β), (𝒰 : Filter (ℝ × β)) ≤ p ×ˢ 𝓟 S → ∀ᶠ a in (𝒰 : Filter (ℝ × β)), P a.1 a.2) :
    ∀ᶠ z in p, ∀ x ∈ S, P z x := by
  have h1 : ∀ᶠ a in p ×ˢ 𝓟 S, P a.1 a.2 := mem_iff_ultrafilter.2 h
  exact eventually_prod_principal_iff.1 h1

theorem tendsto_fst_of_le {l : Filter (ℝ × β)} (hl : l ≤ p ×ˢ 𝓟 S) : Tendsto Prod.fst l p :=
  tendsto_fst.mono_left hl

theorem eventually_mem_of_le {l : Filter (ℝ × β)} (hl : l ≤ p ×ˢ 𝓟 S) : ∀ᶠ a in l, a.2 ∈ S :=
  (tendsto_snd.mono_left hl) (mem_principal_self S)

/-- Along an ultrafilter the images in a compact set converge. -/
theorem exists_tendsto_of_compact {α γ : Type*} [TopologicalSpace γ] {K : Set γ} (hK : IsCompact K)
    (𝒰 : Ultrafilter α) {g : α → γ} (hg : ∀ᶠ a in (𝒰 : Filter α), g a ∈ K) :
    ∃ y ∈ K, Tendsto g 𝒰 (𝓝 y) := by
  obtain ⟨y, hy, h⟩ := hK.ultrafilter_le_nhds (𝒰.map g) (le_principal_iff.2 hg)
  exact ⟨y, hy, h⟩

/-- Uniform convergence to zero on a set gives convergence to zero along moving points of the set. -/
theorem tendsto_zero_of_uniform {α V : Type*} [NormedAddCommGroup V] {l : Filter α} {g : ℝ → β → V}
    (h : TendstoUniformlyOn g 0 p S) {z : α → ℝ} {x : α → β} (hz : Tendsto z l p)
    (hx : ∀ᶠ a in l, x a ∈ S) : Tendsto (fun a => g (z a) (x a)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hz.eventually (Metric.tendstoUniformlyOn_iff.1 h ε hε), hx] with a ha hxa
  rw [dist_comm]
  exact ha _ hxa

end SurfaceEmbedding.CrossingControl
