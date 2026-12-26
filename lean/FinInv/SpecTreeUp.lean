import FinInv.SpecTree

/-!
# Lean statements: the operator topologies, and the upper bound (no proofs)

This belongs to T. S. Tomar, "Operators with invariant subspaces do not form a Borel set", **Theorem A**, and continues
`FinInv/SpecTree.lean`.

* `sot`, `wot`: the strong and the weak operator topology on the space of all bounded
  operators on `ℓ²`. The strong operator topology is the coarsest topology for which all maps `T ↦ T x` are continuous,
  and the weak operator topology is the coarsest one for which all maps `T ↦ ⟨y, T x⟩` are continuous.
* `stmt_coarser`: the weak operator topology is coarser than the strong operator topology, and this one is coarser than
  the norm topology. So `stmt_borel_coarser` in `FinInv/SpecTree.lean` contains these two topologies.
* `stmt_upper`: the operators on `ℓ²` with a nontrivial closed invariant subspace, and the quasinilpotent ones among
  them, form sets that are analytic for the strong operator topology, and so are their intersections with
  every ball `{T : ‖T‖ ≤ R}`. A set is analytic if it is empty or a continuous image of `ℕ → ℕ`, so for a subset of
  the ball it does not matter whether the topology of the ball or that of the whole space is used. In the paper, a set
  is called analytic if its intersections with these balls are analytic.

Together with `stmt_hard` in `FinInv/SpecTree.lean`, `stmt_upper` says that the two sets are complete analytic, with the
Baire space in place of all zero-dimensional Polish spaces. For all these spaces, as in the paper, see
`FinInv/SpecTreeA.lean`.

This file contains definitions and statements only. They are proved in `FinInv/TreeUpper.lean`.
-/

namespace FinInv.Tree

open ISP FinInv.CompLat MeasureTheory

/-- The strong operator topology. -/
@[instance_reducible]
noncomputable def sot : TopologicalSpace (ell2 →L[ℂ] ell2) :=
  TopologicalSpace.induced (fun (T : ell2 →L[ℂ] ell2) (x : ell2) => T x) inferInstance

/-- The weak operator topology. -/
@[instance_reducible]
noncomputable def wot : TopologicalSpace (ell2 →L[ℂ] ell2) :=
  TopologicalSpace.induced (fun (T : ell2 →L[ℂ] ell2) (p : ell2 × ell2) => (inner ℂ p.2 (T p.1) : ℂ)) inferInstance

/-- The quasinilpotent operators. -/
def QN : Set (ell2 →L[ℂ] ell2) := {T | spectrum ℂ T = {0}}

/-- The three topologies. -/
def stmt_coarser : Prop := normTop ≤ sot ∧ sot ≤ wot

/-- **Theorem A**: the upper bound. -/
def stmt_upper : Prop :=
  @AnalyticSet _ sot HasInv ∧ @AnalyticSet _ sot (HasInv ∩ QN) ∧
    ∀ R : ℝ, @AnalyticSet _ sot (HasInv ∩ {T | ‖T‖ ≤ R}) ∧ @AnalyticSet _ sot (HasInv ∩ QN ∩ {T | ‖T‖ ≤ R})

end FinInv.Tree
