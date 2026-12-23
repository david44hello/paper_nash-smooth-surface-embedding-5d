-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.GenericPosition.Step
public import SurfaceEmbedding.Proofs.PreparedList

@[expose] public section

/-!
# General position after a given list

The new disks are added one after the other. Each new disk comes last at its step, so its centre and its linear
part are chosen for all earlier disks at the same time. The radii do not change.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

namespace GenericPosition

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] {ι : Type} [LinearOrder ι]

/-- A list with one more disk at the end is in position. -/
theorem position_concat [Finite ι] {d : ι → CoordDisk M} {D : CoordDisk M} (hd : Position d)
    (h : Added d D) : Position (concat d fun _ : Unit => D) where
  locallyFinite :=
    haveI : Finite (ι ⊕ₗ Unit) := inferInstanceAs (Finite (ι ⊕ Unit))
    locallyFinite_of_finite _
  transverse := by
    rintro (i | i) (j | j) hij p ⟨hp, hp'⟩ v hv hv'
    · exact hd.transverse i j (fun h => hij (congrArg _ h)) p ⟨hp, hp'⟩ v hv hv'
    · exact h.transverse i p ⟨hp, hp'⟩ v hv hv'
    · exact h.transverse j p ⟨hp', hp⟩ v hv' hv
    · exact absurd rfl hij
  no_triple := by
    rintro (i | i) (j | j) (k | k) hij hjk
    · exact hd.no_triple i j k (Sum.Lex.inl_lt_inl_iff.1 hij) (Sum.Lex.inl_lt_inl_iff.1 hjk)
    · exact h.no_triple i j (Sum.Lex.inl_lt_inl_iff.1 hij)
    · exact absurd hjk Sum.Lex.not_inr_lt_inl
    · exact absurd (Sum.Lex.inr_lt_inr_iff.1 hjk) (lt_irrefl _)
    · exact absurd hij Sum.Lex.not_inr_lt_inl
    · exact absurd hij Sum.Lex.not_inr_lt_inl
    · exact absurd hjk Sum.Lex.not_inr_lt_inl
    · exact absurd (Sum.Lex.inr_lt_inr_iff.1 hjk) (lt_irrefl _)
  critical := by
    rintro (i | i) (j | j) hij
    · exact hd.critical i j (Sum.Lex.inl_lt_inl_iff.1 hij)
    · exact h.critical i
    · exact absurd hij Sum.Lex.not_inr_lt_inl
    · exact absurd (Sum.Lex.inr_lt_inr_iff.1 hij) (lt_irrefl _)
  crossing := by
    rintro (i | i) (j | j) (k | k) hij hik hjk p ⟨⟨hj, hk⟩, hi⟩
    · exact hd.crossing i j k (Sum.Lex.inl_lt_inl_iff.1 hij) (Sum.Lex.inl_lt_inl_iff.1 hik)
        (fun h => hjk (congrArg _ h)) p ⟨⟨hj, hk⟩, hi⟩
    · exact (h.crossing i j (Sum.Lex.inl_lt_inl_iff.1 hij) p ⟨⟨hj, hk⟩, hi⟩).1
    · exact (h.crossing i k (Sum.Lex.inl_lt_inl_iff.1 hik) p ⟨⟨hk, hj⟩, hi⟩).2
    · exact absurd rfl hjk
    · exact absurd hij Sum.Lex.not_inr_lt_inl
    · exact absurd hij Sum.Lex.not_inr_lt_inl
    · exact absurd hik Sum.Lex.not_inr_lt_inl
    · exact absurd rfl hjk
  tangency := by
    rintro (i | i)
    · exact hd.tangency i
    · exact h.tangency

/-- The fields of a list with one more disk at the end. -/
theorem fieldsFinite_concat {d : ι → CoordDisk M} {D : CoordDisk M} (hF : FieldsFinite d)
    (h : Added d D) : FieldsFinite (concat d fun _ : Unit => D) := by
  rintro (i | i) (j | j) hij
  · exact hF i j (Sum.Lex.inl_lt_inl_iff.1 hij)
  · exact h.fields i
  · exact absurd hij Sum.Lex.not_inr_lt_inl
  · exact absurd (Sum.Lex.inr_lt_inr_iff.1 hij) (lt_irrefl _)

/-- The place of an entry when the first disk of the second list is moved to the first list. -/
def shift {N : ℕ} (i : ι ⊕ₗ Fin (N + 1)) : (ι ⊕ₗ Unit) ⊕ₗ Fin N :=
  Sum.elim (fun i => toLex (Sum.inl (toLex (Sum.inl i))))
    (Fin.cons (toLex (Sum.inl (toLex (Sum.inr ())))) fun k => toLex (Sum.inr k)) (ofLex i)

theorem strictMono_shift {N : ℕ} : StrictMono (shift (ι := ι) (N := N)) := by
  rintro (i | i) (j | j) hij
  · exact Sum.Lex.inl_lt_inl_iff.2 (Sum.Lex.inl_lt_inl_iff.2 (Sum.Lex.inl_lt_inl_iff.1 hij))
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact Sum.Lex.inl_lt_inl_iff.2 (Sum.Lex.inl_lt_inr _ _)
    · exact Sum.Lex.inl_lt_inr _ _
  · exact absurd hij Sum.Lex.not_inr_lt_inl
  · have h := Sum.Lex.inr_lt_inr_iff.1 hij
    clear hij
    revert h
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro h
    · exact absurd h (lt_irrefl _)
    · exact Sum.Lex.inl_lt_inr _ _
    · exact absurd h (Fin.not_lt_zero _)
    · exact Sum.Lex.inr_lt_inr_iff.2 (Fin.succ_lt_succ_iff.1 h)

omit [LinearOrder ι] in
theorem concat_shift {N : ℕ} (d : ι → CoordDisk M) (D : CoordDisk M) (d' : Fin N → CoordDisk M) :
    (fun i => concat (concat d fun _ : Unit => D) d' (shift i)) =
      concat d (Fin.cons D d' : Fin (N + 1) → CoordDisk M) := by
  funext i
  rcases i with i | i
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) i <;> rfl

theorem fieldsFinite_comp {κ : Type} [LinearOrder κ] {d : ι → CoordDisk M} (h : FieldsFinite d)
    {f : κ → ι} (hf : StrictMono f) : FieldsFinite fun i => d (f i) :=
  fun i j hij => h (f i) (f j) (hf hij)

end GenericPosition

open GenericPosition in
/-- General position for finitely many disks with quadratic phases after a given list. -/
theorem genericPosition : GenericPosition.{u} := by
  intro M _ _ _ _ _ ι _ _ d N
  induction N generalizing ι with
  | zero =>
    intro φ c α L ρ hd hF _ ε _
    refine ⟨c, α, ρ, Fin.elim0, fun i => i.elim0, ?_, ?_⟩
    · have hf : StrictMono fun i : ι ⊕ₗ Fin 0 => Sum.elim id Fin.elim0 (ofLex i) := by
        rintro (i | i) (j | j) hij
        · exact Sum.Lex.inl_lt_inl_iff.1 hij
        · exact j.elim0
        · exact i.elim0
        · exact i.elim0
      convert PreparedList.position_comp hd hf using 1
      funext i
      rcases i with i | i
      · rfl
      · exact i.elim0
    · rintro (i | i) (j | j) hij
      · exact hF i j (Sum.Lex.inl_lt_inl_iff.1 hij)
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0
  | succ N ih =>
    intro φ c α L ρ hd hF h ε hε
    obtain ⟨hφ, hρ, hL, hα, hc⟩ := h 0
    obtain ⟨c₀, α₀, D, hc₀, hα₀, hD, hadd⟩ := exists_disk hd hF hφ hρ hL hα hc hε
    obtain ⟨c', α', ρ', d', h1, h2, h3⟩ := ih (ι ⊕ₗ Unit) (concat d fun _ : Unit => D)
      (fun i => φ i.succ) (fun i => c i.succ) (fun i => α i.succ) (fun i => L i.succ)
      (fun i => ρ i.succ) (position_concat hd hadd) (fieldsFinite_concat hF hadd)
      (fun i => h i.succ) ε hε
    refine ⟨Fin.cons c₀ c', Fin.cons α₀ α', Fin.cons (ρ 0) ρ', Fin.cons D d', ?_, ?_, ?_⟩
    · refine Fin.cases ?_ fun i => h1 i
      exact ⟨hc₀, hα₀, by simpa using hε, hD⟩
    · rw [← concat_shift]
      exact PreparedList.position_comp h2 strictMono_shift
    · rw [← concat_shift]
      exact fieldsFinite_comp h3 strictMono_shift

end SurfaceEmbedding
