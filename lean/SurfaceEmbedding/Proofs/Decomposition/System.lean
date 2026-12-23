-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Block
public import SurfaceEmbedding.Proofs.Decomposition.Index

@[expose] public section

/-!
# The system of all blocks

The surface is covered by relatively compact blocks with a subordinate partition of unity. The members
of the blocks, repeated in cycles, form a system for which the conditions of the decomposition lemma
hold at the parameter zero.
-/

namespace SurfaceEmbedding.Decomposition

open Set Topology Filter Metric Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  [T2Space M] [SecondCountableTopology M]

/-- A partition of unity by compactly supported functions indexed by the natural numbers, with locally
finite neighbourhoods of the supports. -/
theorem exists_partition (M : Type*) [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold (𝓡 2) ∞ M] [T2Space M] [SecondCountableTopology M] :
    ∃ (f : ℕ → M → ℝ) (W : ℕ → Set M), (∀ l, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (f l) ∧ (∀ p, 0 ≤ f l p) ∧
      IsCompact (tsupport (f l)) ∧ IsOpen (W l) ∧ tsupport (f l) ⊆ W l) ∧ LocallyFinite W ∧
      ∀ p, ∑ᶠ l, f l p = 1 := by
  have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E 2) M
  let K : CompactExhaustion M := CompactExhaustion.choice M
  let W : ℕ → Set M := fun l => interior (K (l + 1)) \ K.shiftr l
  have hWo : ∀ l, IsOpen (W l) := fun l =>
    isOpen_interior.sdiff (K.shiftr.isCompact l).isClosed
  have hWc : univ ⊆ ⋃ l, W l := by
    intro x _
    have h1 := K.mem_sdiff_shiftr_find x
    exact mem_iUnion.2 ⟨K.find x, K.subset_interior_succ _ h1.1, h1.2⟩
  have hWf : LocallyFinite W := by
    intro x
    obtain ⟨n, hn⟩ := K.exists_mem x
    refine ⟨interior (K (n + 1)), isOpen_interior.mem_nhds (K.subset_interior_succ n hn), ?_⟩
    refine (finite_Iic (n + 1)).subset ?_
    rintro l ⟨y, hy, hy'⟩
    by_contra hl
    rw [mem_Iic, not_le] at hl
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    exact hy.2 (K.subset (by omega) (interior_subset hy'))
  obtain ⟨g, hg⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) isClosed_univ W hWo hWc
  refine ⟨fun l => g l, W, fun l => ⟨(g l).contMDiff, fun p => g.nonneg l p, ?_, hWo l, hg l⟩, hWf,
    fun p => g.sum_eq_one (mem_univ p)⟩
  exact (K.isCompact (l + 1)).of_isClosed_subset (isClosed_tsupport _)
    ((hg l).trans (sdiff_subset.trans interior_subset))

section Build

variable {N m : ℕ → ℕ}

/-- The system built from the blocks. -/
noncomputable def mkSys (N : ℕ → ℕ) (B : ∀ l, Sys M (Fin (m l))) {W : ℕ → Set M}
    (hW : LocallyFinite W) (hB : ∀ l q, ((B l).tri q).big ⊆ W l) : Sys M (Idx N m) where
  tri i := (B i.1).tri i.2.2
  dir i := (B i.1).dir i.2.2
  w i p := (N i.1 : ℝ)⁻¹ * (B i.1).w i.2.2 p
  w_smooth i := contMDiff_const.mul ((B i.1).w_smooth i.2.2)
  w_nonneg i p := mul_nonneg (by positivity) ((B i.1).w_nonneg i.2.2 p)
  lf := by
    intro p
    obtain ⟨U, hU, hf⟩ := hW p
    refine ⟨U, hU, (Idx.blocks hf.toFinset : Finset (Idx N m)).finite_toSet.subset ?_⟩
    rintro i ⟨x, hx, hxU⟩
    exact Idx.mem_blocks.2 (hf.mem_toFinset.2 ⟨x, hB _ _ hx, hxU⟩)

variable {B : ∀ l, Sys M (Fin (m l))} {W : ℕ → Set M} {hW : LocallyFinite W}
  {hB : ∀ l q, ((B l).tri q).big ⊆ W l}

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 2) ∞ M] in
lemma mkSys_term (i : Idx N m) (p : M) :
    (mkSys N B hW hB).term i 0 p = (N i.1 : ℝ)⁻¹ • (B i.1).term i.2.2 0 p := by
  rw [Sys.term, Sys.term, smul_smul]
  congr 1
  simp only [Sys.wt, mkSys, Prod.fst_zero, add_zero]
  ring

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 2) ∞ M] in
lemma mkSys_termR (φ : OpenPartialHomeomorph M (E 2)) (i : Idx N m) (x : E 2) :
    (mkSys N B hW hB).termR φ i 0 x = (N i.1 : ℝ)⁻¹ • (B i.1).termR φ i.2.2 0 x := by
  rw [Sys.termR, Sys.termR, smul_smul]
  congr 1
  simp only [Sys.wt, mkSys, Prod.fst_zero, add_zero]
  ring

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 2) ∞ M] in
lemma adm_zero {ι : Type*} (S : Sys M ι) : S.Adm fun _ => 0 := fun i => by
  simpa using (S.tri i).δ_pos

omit [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 2) ∞ M] in
/-- At the parameter zero the operator is the identity. -/
lemma mkSys_opA {γ₀ γ₁ : ℕ → Ten M} {h : Ten M} {f : ℕ → M → ℝ} (hN : ∀ l, 0 < N l)
    (hBl : ∀ l, IsBlock (B l) (γ₀ l) (γ₁ l) h (f l)) (hfW : ∀ l, tsupport (f l) ⊆ W l)
    (hf1 : ∀ p, ∑ᶠ l, f l p = 1) (p : M) : (mkSys N B hW hB).opA (fun _ => 0) p = 1 := by
  obtain ⟨U, hU, hf⟩ := hW p
  have hpU := mem_of_mem_nhds hU
  have k1 : ∀ i ∉ (Idx.blocks hf.toFinset : Finset (Idx N m)),
      p ∉ ((mkSys N B hW hB).tri i).big := by
    intro i hi hp
    exact hi (Idx.mem_blocks.2 (hf.mem_toFinset.2 ⟨p, hB _ _ hp, hpU⟩))
  rw [Sys.opA_eq_sum (adm_zero _) k1]
  ext1 H
  have k2 : ∑ l ∈ hf.toFinset, f l p = 1 := by
    rw [← hf1 p, finsum_eq_sum_of_support_subset]
    intro l hl
    exact hf.mem_toFinset.2 ⟨p, hfW l (subset_tsupport _ hl), hpU⟩
  have k3 : ∀ l, N l • ∑ q, (N l : ℝ)⁻¹ • (B l).term q 0 p H = f l p • (H - asymL H) := by
    intro l
    have : (N l : ℝ) ≠ 0 := by exact_mod_cast (hN l).ne'
    rw [← Finset.smul_sum, (hBl l).sum_eq, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ this, one_smul]
  rw [add_apply, sum_apply]
  simp only [mkSys_term, smul_apply]
  rw [Idx.sum_blocks hf.toFinset fun l q => (N l : ℝ)⁻¹ • (B l).term q 0 p H]
  simp only [k3]
  rw [← Finset.sum_smul, k2, one_smul, one_apply_eq_self]
  abel

omit [T2Space M] [SecondCountableTopology M] in
/-- The sum of a block, read in a chart. -/
lemma block_sum_read {m : ℕ} {S : Sys M (Fin m)} {γ₀ γ₁ h : Ten M} {f : M → ℝ}
    (hS : IsBlock S γ₀ γ₁ h f) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target) {T : Ten M}
    (hT : ∀ p v w, T p v w = T p w v) :
    ∑ q, S.termR φ q 0 x (rd T φ x) = f (φ.symm x) • rd T φ x := by
  have k1 := hS.sum_eq (φ.symm x) (tb T (φ.symm x))
  rw [asymL_eq_zero (H := tb T (φ.symm x)) fun i j => hT _ _ _, sub_zero] at k1
  have k2 := congrArg (pullL (frB φ x)) k1
  rw [map_sum, map_smul, pullL_apply, ← rd_eq_pull] at k2
  rw [← k2]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [rd_eq_pull, Sys.termR_pull hφ hx]
  rfl

end Build

/-- For every surface there is a system for which the conditions hold at the parameter zero. -/
theorem exists_system {γ h : Ten M} (hγ : IsSmoothSym γ) (hγpos : IsPos γ) (hh : IsSmoothSym h)
    (hhpos : IsPos h) {ψ : M → ℝ} (hψ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    {𝒰 : Set (Set M)} (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (hcov : ⋃₀ 𝒰 = univ) :
    ∃ (N m : ℕ → ℕ) (S : Sys M (Idx N m)), (∀ p, ∃ i, p ∈ (S.tri i).big) ∧
      (∀ i, ∃ U ∈ 𝒰, (S.tri i).big ⊆ U) ∧
      ∀ i, ∀ x ∈ closedBall (S.tri i).c ((S.tri i).R + (S.tri i).δ),
        S.Good (fun i => Finset.Iio i) γ h (fun p => ψ p • h p) (fun _ => 0) i x := by
  obtain ⟨f, W, hfW, hW, hf1⟩ := exists_partition M
  set h' : Ten M := fun p => ψ p • h p with hh'def
  have hh' : IsSmoothSym h' := isSmoothSym_smul hh hψ
  have hnn : ∀ p, ∀ v : TangentSpace (𝓡 2) p, 0 ≤ h' p v v := fun p v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact mul_nonneg (hψ0 p) (hhpos p v hv).le
  -- the metric before a block and the increment of a block
  set F : ℕ → M → ℝ := fun l p => ∑ a ∈ Finset.range l, f a p with hF
  have hFs : ∀ l, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (F l) := fun l =>
    ContMDiff.sum fun a _ => (hfW a).1
  have hF0 : ∀ l p, 0 ≤ F l p := fun l p => Finset.sum_nonneg fun a _ => (hfW a).2.1 p
  set γ₀ : ℕ → Ten M := fun l => γ + fun p => F l p • h' p with hγ₀
  set γ₁ : ℕ → Ten M := fun l p => f l p • h' p with hγ₁
  have h0 : ∀ l, IsSmoothSym (γ₀ l) := fun l => hγ.add (isSmoothSym_smul hh' (hFs l))
  have h1 : ∀ l, IsSmoothSym (γ₁ l) := fun l => isSmoothSym_smul hh' (hfW l).1
  have hpos : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, IsPos (γ₀ l + fun p => t • γ₁ l p) := by
    intro l t ht p v hv
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (hγpos p v hv)
      (mul_nonneg (hF0 l p) (hnn p v)))
      (mul_nonneg ht.1 (mul_nonneg ((hfW l).2.1 p) (hnn p v)))
  have hblock := fun l => exists_block (h0 l) (h1 l) (hpos l) hh hhpos (hfW l).1 (hfW l).2.1
    (hfW l).2.2.1 (hfW l).2.2.2.1 (hfW l).2.2.2.2 h𝒰 hcov
  choose m B hBl hBW using hblock
  have hcyc := fun l => exists_cycles (hBl l) (h0 l) (h1 l) (hpos l) hh' fun q => Finset.Iio q
  choose N hN hcyc using hcyc
  set S := mkSys N B hW fun l q => (hBW l q).1 with hS
  have hA : ∀ p, S.opA (fun _ => 0) p = 1 :=
    mkSys_opA hN hBl (fun l => (hfW l).2.2.2.2) hf1
  have hadm : S.Adm fun _ => 0 := adm_zero S
  refine ⟨N, m, S, ?_, fun i => (hBW _ _).2, ?_⟩
  · intro p
    by_contra hne
    push Not at hne
    have k1 := Sys.opA_eq_sum (J := ∅) hadm fun i _ => hne i
    rw [hA, Finset.sum_empty, add_zero] at k1
    have k2 := congrArg (fun A : Bil →L[ℝ] Bil => A (sqF fun _ => 1) 0 0) k1
    simp [asymL_apply, sqF] at k2
  · intro i x hx
    set φ := (S.tri i).φ with hφ'
    have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := (S.tri i).φ_mem
    have hsol : ∀ (H : Ten M), ∀ y ∈ φ.target, S.solR φ (fun _ => 0) H y = rd H φ y := by
      intro H y hy
      rw [rd_eq_pull, Sys.solR, rd_eq_pull,
        ← Sys.pull_inverse hφ hadm hy (by rw [hA]; exact isUnit_one), hA, Ring.inverse_one, one_apply_eq_self]
    have hxt : x ∈ φ.target := (S.tri i).closedBall_subset_target hx
    have hNi : (N i.1 : ℝ) ≠ 0 := by exact_mod_cast (hN i.1).ne'
    set τ : ℝ := (N i.1 : ℝ)⁻¹ * (i.2.1 : ℕ) with hτ
    have hτ1 : τ ∈ Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [hτ, inv_mul_le_iff₀ (by exact_mod_cast hN i.1), mul_one]
        exact_mod_cast i.2.1.2.le
    -- the partial sums in the chart of the disk
    have hpart : ∀ y ∈ φ.target, S.partR φ (fun _ => 0) (Finset.Iio i) γ h' y =
        rd (γ₀ i.1) φ y + τ • rd (γ₁ i.1) φ y + (N i.1 : ℝ)⁻¹ • ∑ j ∈ Finset.Iio i.2.2,
          (B i.1).termR φ j 0 y (rd h' φ y) := by
      intro y hy
      have k1 : ∀ l, ∑ q, (N l : ℝ)⁻¹ • (B l).termR φ q 0 y (rd h' φ y) =
          (N l : ℝ)⁻¹ • f l (φ.symm y) • rd h' φ y := fun l => by
        rw [← Finset.smul_sum, block_sum_read (hBl l) hφ hy hh'.1]
      have k2 : ∀ l, N l • (N l : ℝ)⁻¹ • f l (φ.symm y) • rd h' φ y =
          f l (φ.symm y) • rd h' φ y := fun l => by
        have : (N l : ℝ) ≠ 0 := by exact_mod_cast (hN l).ne'
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ this, one_smul]
      rw [Sys.partR, hsol h' y hy]
      simp only [hS, mkSys_termR, smul_apply]
      rw [Idx.sum_Iio i fun l q => (N l : ℝ)⁻¹ • (B l).termR φ q 0 y (rd h' φ y)]
      simp only [k1, k2]
      have k3 : rd (γ₀ i.1) φ y = rd γ φ y + F i.1 (φ.symm y) • rd h' φ y := rfl
      have k4 : rd (γ₁ i.1) φ y = f i.1 (φ.symm y) • rd h' φ y := rfl
      rw [k3, k4, ← Finset.sum_smul, ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul (_ : ℝ) (N i.1 : ℝ)⁻¹, mul_comm ((i.2.1 : ℕ) : ℝ), ← hτ]
      abel
    have hpart' : S.partR φ (fun _ => 0) (Finset.Iio i) γ h' =ᶠ[𝓝 x] fun y =>
        rd (γ₀ i.1) φ y + τ • rd (γ₁ i.1) φ y + (N i.1 : ℝ)⁻¹ • ∑ j ∈ Finset.Iio i.2.2,
          (B i.1).termR φ j 0 y (rd h' φ y) := by
      filter_upwards [φ.open_target.mem_nhds hxt] with y hy using hpart y hy
    have hpd : pdB (S.partR φ (fun _ => 0) (Finset.Iio i) γ h') x = pdB (fun y =>
        rd (γ₀ i.1) φ y + τ • rd (γ₁ i.1) φ y + (N i.1 : ℝ)⁻¹ • ∑ j ∈ Finset.Iio i.2.2,
          (B i.1).termR φ j 0 y (rd h' φ y)) x := by
      funext k
      rw [pdB, hpart'.fderiv_eq]
      rfl
    have hc := hcyc i.1 i.2.2 x hx τ hτ1
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (Sys.isUnit_opR_iff hφ hadm hxt).2 (by rw [hA]; exact isUnit_one)
    · rw [hsol h x hxt]
      have k1 : S.cfR φ i x = coef (fun s => phaseC ((S.tri i).α s) (S.tri i).L (S.tri i).c x)
          (S.dir i) := by
        rw [Sys.cfR]
        congr 1
        funext s
        exact (S.tri i).cov_read_self _ hxt
      rw [k1]
      exact (hBl i.1).coef_pos i.2.2 x hx
    · rw [hpart x hxt]
      exact hc.1
    · rw [hpart x hxt, hpd]
      have k1 : (S.tri i).α (S.dir i) + (0 : ℝ × E 2).2 = (S.tri i).α (S.dir i) := add_zero _
      rw [k1]
      exact hc.2

end SurfaceEmbedding.Decomposition
