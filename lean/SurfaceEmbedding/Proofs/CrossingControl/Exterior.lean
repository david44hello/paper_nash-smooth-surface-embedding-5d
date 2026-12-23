-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CrossingControl.Frames
public import SurfaceEmbedding.Proofs.CrossingControl.Compactness

@[expose] public section

/-!
# Convergence of the second form off the disk

Along a filter of pairs `(z, q)` with `z → 0` and `q → q₀` in the exterior, the derivatives of first and
second order converge in every chart. So the second form on the fields of the disks converges, and so
does the normalized projection of the old normal.
-/

namespace SurfaceEmbedding.CrossingControl

open Set Topology Manifold Filter
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {f : ℝ → M → E 4} {F : M → E 4} {S : Set M} {q : ℕ} {l : Filter (ℝ × M)} {p₀ : M}
  {φ : OpenPartialHomeomorph M (E 2)}

/-- A filter of pairs that converges to `p₀` in the exterior set `S`, for maps that converge there. -/
structure ExtLim (f : ℝ → M → E 4) (F : M → E 4) (S : Set M) (l : Filter (ℝ × M)) (p₀ : M) : Prop where
  imm : Imm F
  imm_z : ∀ᶠ z in 𝓝[>] (0 : ℝ), Imm (f z)
  conv : TendstoCq 2 f F S
  le : l ≤ 𝓝[>] (0 : ℝ) ×ˢ 𝓟 S
  lim : Tendsto Prod.snd l (𝓝 p₀)

omit [IsManifold (𝓡 2) ∞ M] in
theorem ExtLim.eventually_imm (h : ExtLim f F S l p₀) : ∀ᶠ a in l, Imm (f a.1) :=
  (tendsto_fst_of_le h.le).eventually h.imm_z

theorem pdv_fun_sub {G H : E 2 → E 4} {x : E 2} (hG : ContDiffAt ℝ ∞ G x) (hH : ContDiffAt ℝ ∞ H x)
    (i : Fin 2) : pdv i (fun y => G y - H y) x = pdv i G x - pdv i H x := by
  rw [pdv, fderiv_fun_sub (hG.differentiableAt (by simp)) (hH.differentiableAt (by simp))]
  rfl

theorem pdv_pdv_fun_sub {G H : E 2 → E 4} {U : Set (E 2)} (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hH : ContDiffOn ℝ ∞ H U) {x : E 2} (hx : x ∈ U) (i j : Fin 2) :
    pdv i (pdv j (fun y => G y - H y)) x = pdv i (pdv j G) x - pdv i (pdv j H) x := by
  have hG' := fun y (hy : y ∈ U) => hG.contDiffAt (hU.mem_nhds hy)
  have hH' := fun y (hy : y ∈ U) => hH.contDiffAt (hU.mem_nhds hy)
  have h1 : pdv j (fun y => G y - H y) =ᶠ[𝓝 x] fun y => pdv j G y - pdv j H y := by
    filter_upwards [hU.mem_nhds hx] with y hy using pdv_fun_sub (hG' y hy) (hH' y hy) j
  rw [pdv_congr h1, pdv_fun_sub (contDiffAt_pdv (hG' x hx) j) (contDiffAt_pdv (hH' x hx) j)]

omit [IsManifold (𝓡 2) ∞ M] in
/-- The iterated derivatives of the difference tend to zero along the filter. -/
theorem ExtLim.tendsto_iterated (h : ExtLim f F S l p₀) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p₀ ∈ φ.source) {k : ℕ} (hk : k ≤ 2) :
    Tendsto (fun a : ℝ × M => iteratedFDeriv ℝ k (fun y => f a.1 (φ.symm y) - F (φ.symm y)) (φ a.2)) l
      (𝓝 0) := by
  obtain ⟨r, hr, hrt⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (φ.open_target.mem_nhds (φ.map_source hp))
  refine tendsto_zero_of_uniform (h.conv φ hφ _ hrt (isCompact_closedBall _ _) k hk)
    (tendsto_fst_of_le h.le) ?_
  filter_upwards [eventually_mem_of_le h.le, h.lim (φ.open_source.mem_nhds hp),
    ((φ.continuousAt hp).tendsto.comp h.lim) (Metric.closedBall_mem_nhds _ hr)] with a h1 h2 h3
  exact ⟨h3, by simpa [φ.left_inv h2] using h1⟩

omit [IsManifold (𝓡 2) ∞ M] in
theorem ExtLim.tendsto_chart (h : ExtLim f F S l p₀) (hp : p₀ ∈ φ.source) :
    Tendsto (fun a : ℝ × M => φ a.2) l (𝓝 (φ p₀)) := (φ.continuousAt hp).tendsto.comp h.lim

omit [IsManifold (𝓡 2) ∞ M] in
theorem ExtLim.tendsto_pdv (h : ExtLim f F S l p₀) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p₀ ∈ φ.source) (i : Fin 2) :
    Tendsto (fun a : ℝ × M => pdv i (f a.1 ∘ φ.symm) (φ a.2)) l (𝓝 (pdv i (F ∘ φ.symm) (φ p₀))) := by
  have hx := φ.map_source hp
  have h1 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E 2) (E 4)
    (fun _ => e i)).continuous.tendsto 0).comp (h.tendsto_iterated hφ hp one_le_two)
  rw [map_zero] at h1
  have h2 : Tendsto (fun a : ℝ × M => pdv i (F ∘ φ.symm) (φ a.2)) l (𝓝 (pdv i (F ∘ φ.symm) (φ p₀))) :=
    ((contDiffAt_pdv (contDiffAt_read h.imm.1 hφ hx) i).continuousAt.tendsto).comp (h.tendsto_chart hp)
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [h.eventually_imm, h.lim (φ.open_source.mem_nhds hp)] with a ha hs
  have hxa := φ.map_source hs
  have h4 := pdv_fun_sub (contDiffAt_read ha.1 hφ hxa) (contDiffAt_read h.imm.1 hφ hxa) i
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply]
  change pdv i (fun y => (f a.1 ∘ φ.symm) y - (F ∘ φ.symm) y) (φ a.2) + _ = _
  rw [h4, sub_add_cancel]

omit [IsManifold (𝓡 2) ∞ M] in
theorem ExtLim.tendsto_pdv_pdv (h : ExtLim f F S l p₀) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p₀ ∈ φ.source) (i j : Fin 2) :
    Tendsto (fun a : ℝ × M => pdv i (pdv j (f a.1 ∘ φ.symm)) (φ a.2)) l
      (𝓝 (pdv i (pdv j (F ∘ φ.symm)) (φ p₀))) := by
  have hx := φ.map_source hp
  have h1 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E 2) (E 4)
    (![e i, e j])).continuous.tendsto 0).comp (h.tendsto_iterated hφ hp le_rfl)
  rw [map_zero] at h1
  have h2 : Tendsto (fun a : ℝ × M => pdv i (pdv j (F ∘ φ.symm)) (φ a.2)) l
      (𝓝 (pdv i (pdv j (F ∘ φ.symm)) (φ p₀))) :=
    ((contDiffAt_pdv (contDiffAt_pdv (contDiffAt_read h.imm.1 hφ hx) j) i).continuousAt.tendsto).comp
      (h.tendsto_chart hp)
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [h.eventually_imm, h.lim (φ.open_source.mem_nhds hp)] with a ha hs
  have hxa := φ.map_source hs
  have hs1 := contDiffAt_read ha.1 hφ hxa
  have hs2 := contDiffAt_read h.imm.1 hφ hxa
  have h4 := pdv_pdv_fun_sub φ.open_target (contDiffOn_read ha.1 hφ) (contDiffOn_read h.imm.1 hφ)
    hxa i j
  have h5 := pdv_pdv (G := fun y => (f a.1 ∘ φ.symm) y - (F ∘ φ.symm) y) (hs1.sub hs2) i j
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply, iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (fun y => (f a.1 ∘ φ.symm) y - (F ∘ φ.symm) y)) (φ a.2) (e i) (e j) + _ = _
  rw [← h5, h4, sub_add_cancel]

omit [IsManifold (𝓡 2) ∞ M] in
theorem ExtLim.tendsto_hessAt (h : ExtLim f F S l p₀) {d : CoordDisk M} (hp : p₀ ∈ d.coord.source)
    (i j : Fin 2) : Tendsto (fun a : ℝ × M => hessAt (f a.1) d i j a.2) l (𝓝 (hessAt F d i j p₀)) := by
  have hx := d.coord.map_source hp
  have hinj := injective_fderiv_read_imm h.imm d.coord_mem hx
  have h1 := tendsto_nproj (gramDet_pdv_pos hinj).ne' (h.tendsto_pdv d.coord_mem hp 0)
    (h.tendsto_pdv d.coord_mem hp 1) (h.tendsto_pdv_pdv d.coord_mem hp i j)
  have h2 : hessAt F d i j p₀ = nproj (pdv 0 (F ∘ d.coord.symm) (d.coord p₀))
      (pdv 1 (F ∘ d.coord.symm) (d.coord p₀)) (pdv i (pdv j (F ∘ d.coord.symm)) (d.coord p₀)) :=
    normalHess_eq_nproj (contDiffAt_read h.imm.1 d.coord_mem hx) hinj i j
  rw [h2]
  refine h1.congr' ?_
  filter_upwards [h.eventually_imm, h.lim (d.coord.open_source.mem_nhds hp)] with a ha hs
  have hxa := d.coord.map_source hs
  exact (normalHess_eq_nproj (contDiffAt_read ha.1 d.coord_mem hxa)
    (injective_fderiv_read_imm ha d.coord_mem hxa) i j).symm

theorem tendsto_form {α : Type*} {l : Filter α} {R Z A : α → E 4} {R₀ Z₀ A₀ : E 4}
    {b c b' c' : α → ℝ} {b₀ c₀ b₀' c₀' : ℝ} (hR : Tendsto R l (𝓝 R₀)) (hZ : Tendsto Z l (𝓝 Z₀))
    (hA : Tendsto A l (𝓝 A₀)) (hb : Tendsto b l (𝓝 b₀)) (hc : Tendsto c l (𝓝 c₀))
    (hb' : Tendsto b' l (𝓝 b₀')) (hc' : Tendsto c' l (𝓝 c₀')) :
    Tendsto (fun a => form (R a) (Z a) (A a) (b a) (c a) (b' a) (c' a)) l
      (𝓝 (form R₀ Z₀ A₀ b₀ c₀ b₀' c₀')) :=
  (((hb.mul hb').smul hR).add (((hb.mul hc').add (hc.mul hb')).smul hZ)).add ((hc.mul hc').smul hA)

theorem tendsto_coef {α : Type*} {l : Filter α} {x : α → M} {d d' : CoordDisk M}
    (hp : p₀ ∈ d.coord.source) (hp' : p₀ ∈ d'.coord.source) (hx : Tendsto x l (𝓝 p₀)) (i : Fin 2) :
    Tendsto (fun a => coef d d' (x a) i) l (𝓝 (coef d d' p₀ i)) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).comp ((continuousAt_coef hp hp').tendsto.comp hx)

/-- The second form on the fields of two disks converges in the exterior. -/
theorem ExtLim.tendsto_secondForm (h : ExtLim f F S l p₀) {d₁ d₂ : CoordDisk M}
    (hp : p₀ ∈ d₁.coord.source) (hp' : p₀ ∈ d₂.coord.source) :
    Tendsto (fun a : ℝ × M => secondForm (f a.1) a.2 (d₁.Y a.2) (d₂.Y a.2)) l
      (𝓝 (secondForm F p₀ (d₁.Y p₀) (d₂.Y p₀))) := by
  rw [secondForm_Y h.imm d₁ d₁ d₂ hp]
  refine (tendsto_form (h.tendsto_hessAt hp 0 0) (h.tendsto_hessAt hp 0 1) (h.tendsto_hessAt hp 1 1)
    (tendsto_coef hp hp h.lim 0) (tendsto_coef hp hp h.lim 1) (tendsto_coef hp hp' h.lim 0)
    (tendsto_coef hp hp' h.lim 1)).congr' ?_
  filter_upwards [h.eventually_imm, h.lim (d₁.coord.open_source.mem_nhds hp)] with a ha hs
  exact (secondForm_Y ha d₁ d₁ d₂ hs).symm

/-- The normal projection converges in the exterior. -/
theorem ExtLim.tendsto_proj (h : ExtLim f F S l p₀) {s : ℝ × M → E 4} {w : E 4}
    (hs : Tendsto s l (𝓝 w)) :
    Tendsto (fun a : ℝ × M => (normalSpace (f a.1) a.2).starProjection (s a)) l
      (𝓝 ((normalSpace F p₀).starProjection w)) := by
  set φ := chartAt (E 2) p₀
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p₀
  have hp : p₀ ∈ φ.source := mem_chart_source _ p₀
  have hinj := injective_fderiv_read_imm h.imm hφ (φ.map_source hp)
  rw [starProjection_normalSpace h.imm hφ hp]
  refine (tendsto_nproj (gramDet_pdv_pos hinj).ne' (h.tendsto_pdv hφ hp 0) (h.tendsto_pdv hφ hp 1)
    hs).congr' ?_
  filter_upwards [h.eventually_imm, h.lim (φ.open_source.mem_nhds hp)] with a ha hsa
  exact (starProjection_normalSpace ha hφ hsa _).symm

/-- The transported normal has the same limit as the old normal. -/
theorem ExtLim.tendsto_transport (h : ExtLim f F S l p₀) {n : M → E 4} {w : E 4}
    (hn : Tendsto (fun a : ℝ × M => n a.2) l (𝓝 w)) (hw : w ∈ normalSpace F p₀) (hw1 : ‖w‖ = 1) :
    Tendsto (fun a : ℝ × M => (normalSpace (f a.1) a.2).starProjection (n a.2)) l (𝓝 w) ∧
      Tendsto (fun a : ℝ × M => transport (f a.1) n a.2) l (𝓝 w) := by
  have h1 := h.tendsto_proj hn
  rw [Submodule.starProjection_eq_self_iff.2 hw] at h1
  refine ⟨h1, ?_⟩
  have h2 := (h1.norm.inv₀ (by rw [hw1]; exact one_ne_zero)).smul h1
  rwa [hw1, inv_one, one_smul] at h2

end SurfaceEmbedding.CrossingControl
