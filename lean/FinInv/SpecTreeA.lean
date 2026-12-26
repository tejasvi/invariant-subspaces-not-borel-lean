import FinInv.SpecTreeHyp

/-!
# Lean statement: Theorem A as in the paper (no proofs)

T. S. Tomar, "Operators with invariant subspaces do not form a Borel set", **Theorem A**: "The set of all operators on
`ℓ²` that have a nontrivial closed invariant subspace is complete analytic. The same is true for the set of all
operators that have a nontrivial hyperinvariant subspace, and for the intersections of these two sets with the set of
all quasinilpotent operators. None of these sets is a Borel set, and none of them is a Borel subset of `𝓑(ℓ²)` for the
norm topology."

* `CompleteAnalytic X`: the definition in the introduction of the paper. The set `X` is analytic, and for every analytic
  subset `A` of a zero-dimensional Polish space `Y` there is a map `g : Y → 𝓑(ℓ²)`, continuous for the operator norm and
  with bounded range, such that `A = {y ∈ Y : g(y) ∈ X}`. "Analytic" is stated for the strong operator topology, for `X`
  and for the intersections of `X` with all balls `{T : ‖T‖ ≤ R}`; the paper uses the intersections. "Zero-dimensional"
  is stated in the form that the sets that are open and closed form a basis of the topology of `Y`.
* `NotBorel X`: the set `X` is not a Borel set for the norm topology, nor for any topology that is coarser than the norm
  topology. By `stmt_coarser` in `FinInv/SpecTreeUp.lean` this contains the strong and the weak operator topology.
* `stmt_theoremA`: **Theorem A**, for the four sets.

The other definitions are in `FinInv/SpecTree.lean`, `FinInv/SpecTreeUp.lean` and `FinInv/SpecTreeHyp.lean`. The
statements in those files are made for the Baire space `ℕ → ℕ` in place of all zero-dimensional Polish spaces.

This file contains definitions and a statement only; `theoremA` in `FinInv/TreeA.lean` proves it.
-/

namespace FinInv.Tree

open ISP FinInv.CompLat MeasureTheory

universe u

/-- **Complete analytic sets** of operators. -/
def CompleteAnalytic (X : Set (ell2 →L[ℂ] ell2)) : Prop :=
  (@AnalyticSet _ sot X ∧ ∀ R : ℝ, @AnalyticSet _ sot (X ∩ {T | ‖T‖ ≤ R})) ∧
    ∀ (Y : Type u) [TopologicalSpace Y] [PolishSpace Y],
      TopologicalSpace.IsTopologicalBasis {s : Set Y | IsClopen s} → ∀ A : Set Y, AnalyticSet A →
        ∃ g : Y → (ell2 →L[ℂ] ell2), Continuous g ∧ (∃ C : ℝ, ∀ y, ‖g y‖ ≤ C) ∧ ∀ y, y ∈ A ↔ g y ∈ X

/-- The set is not a Borel set for the norm topology, nor for any coarser topology. -/
def NotBorel (X : Set (ell2 →L[ℂ] ell2)) : Prop :=
  ¬ @MeasurableSet _ (borel (ell2 →L[ℂ] ell2)) X ∧
    ∀ t : TopologicalSpace (ell2 →L[ℂ] ell2), normTop ≤ t → ¬ @MeasurableSet _ (@borel _ t) X

/-- **Theorem A.** -/
def stmt_theoremA : Prop :=
  (CompleteAnalytic.{u} HasInv ∧ NotBorel HasInv) ∧ (CompleteAnalytic.{u} HasHyp ∧ NotBorel HasHyp) ∧
    (CompleteAnalytic.{u} (HasInv ∩ QN) ∧ NotBorel (HasInv ∩ QN)) ∧
    (CompleteAnalytic.{u} (HasHyp ∩ QN) ∧ NotBorel (HasHyp ∩ QN))

end FinInv.Tree
