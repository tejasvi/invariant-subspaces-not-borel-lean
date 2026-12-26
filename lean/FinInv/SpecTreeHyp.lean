import FinInv.SpecTreeUp

/-!
# Lean statements: operators with a hyperinvariant subspace do not form a Borel set (no proofs)

This belongs to T. S. Tomar, "Operators with invariant subspaces do not form a Borel set", **Theorem A**, and continues
`FinInv/SpecTree.lean`, where the theorem is quoted, and `FinInv/SpecTreeUp.lean`. Those files treat the closed
invariant subspaces. This file contains the same statements for the hyperinvariant subspaces: "The same is true for the
set of all operators that have a nontrivial hyperinvariant subspace, and for the intersections of these two sets with
the set of all quasinilpotent operators."

* `HasHyp`: the operators `T` on `ℓ²` for which there is a closed subspace different from `0` and `ℓ²` that is invariant
  under all bounded operators that commute with `T`. Since `T` commutes with itself, such a subspace is invariant under
  `T`.
* `stmt_tree_hyp`: a map `S ↦ T_S` of the Cantor space into the quasinilpotent contractions on `ℓ²`, continuous for the
  operator norm, such that the following three statements are equivalent for every `S`: `T_S` has a nontrivial closed
  invariant subspace; `T_S` has a nontrivial hyperinvariant subspace; `S` contains an infinite branch. Moreover every
  closed invariant subspace of `T_S` is hyperinvariant. This belongs to Theorem E(a) and (b) of the paper, for the
  lattice with two elements. Part (b) says moreover that every operator that commutes with `T_S` is a strong limit of
  polynomials in `T_S`. This is not a part of the statement; see `exists_seq_poly` and `mem_polyWOT` in
  `FinInv/TreeComm.lean`.
* `stmt_hyp_borel`: `HasHyp` is not a Borel set for the norm topology, and the same holds for the quasinilpotent
  operators in `HasHyp`. `stmt_hyp_coarser`: the same for every topology that is coarser than the norm topology.
* `stmt_hyp_hard`: for every analytic subset `A` of the Baire space there is a map `g` into the quasinilpotent
  contractions, continuous for the operator norm, with `A = {y : g(y) ∈ HasHyp}`.
* `stmt_hyp_upper`: `HasHyp` and the set of the quasinilpotent operators in `HasHyp` are analytic for the strong
  operator topology, and so are their intersections with every ball `{T : ‖T‖ ≤ R}`.

So the two sets are complete analytic, with the Baire space in place of all zero-dimensional Polish spaces, as in
`FinInv/SpecTree.lean`; for the second set note that the values of `g` in `stmt_hyp_hard` are quasinilpotent. For all
these spaces, as in the paper, see `stmt_theoremA` in `FinInv/SpecTreeA.lean`. The notation is that of the two files.
`QN` is the set of the quasinilpotent operators, and `sot` is the strong operator topology.

This file contains definitions and statements only. They are proved in `FinInv/TreeHyp.lean` and
`FinInv/TreeHypUp.lean`.
-/

namespace FinInv.Tree

open ISP FinInv.CompLat MeasureTheory

/-- The operators with a nontrivial hyperinvariant subspace. -/
def HasHyp : Set (ell2 →L[ℂ] ell2) :=
  {T | ∃ M : Submodule ℂ ell2, IsClosed (M : Set ell2) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
    ∀ B : ell2 →L[ℂ] ell2, B * T = T * B → ∀ x ∈ M, B x ∈ M}

/-- **The operator of a set of nodes**, with hyperinvariant subspaces. -/
def stmt_tree_hyp : Prop :=
  ∃ f : (ℕ → Bool) → (ell2 →L[ℂ] ell2), Continuous f ∧ (∀ S, ‖f S‖ ≤ 1 ∧ spectrum ℂ (f S) = {0}) ∧
    ∀ S, (f S ∈ HasInv ↔ Branch S) ∧ (f S ∈ HasHyp ↔ Branch S) ∧
      ∀ M ∈ Lat (f S), ∀ B : ell2 →L[ℂ] ell2, B * f S = f S * B → ∀ x ∈ M, B x ∈ M

/-- **Theorem A** for hyperinvariant subspaces, for the norm topology. -/
def stmt_hyp_borel : Prop :=
  ¬ @MeasurableSet _ (borel (ell2 →L[ℂ] ell2)) HasHyp ∧ ¬ @MeasurableSet _ (borel (ell2 →L[ℂ] ell2)) (HasHyp ∩ QN)

/-- **Theorem A** for hyperinvariant subspaces, for all coarser topologies. In Mathlib `t₁ ≤ t` means that `t` is
coarser than `t₁`. -/
def stmt_hyp_coarser : Prop :=
  ∀ t : TopologicalSpace (ell2 →L[ℂ] ell2), normTop ≤ t →
    ¬ @MeasurableSet _ (@borel _ t) HasHyp ∧ ¬ @MeasurableSet _ (@borel _ t) (HasHyp ∩ QN)

/-- **Theorem A** for hyperinvariant subspaces: every analytic set is reduced to `HasHyp`. -/
def stmt_hyp_hard : Prop :=
  ∀ A : Set (ℕ → ℕ), AnalyticSet A → ∃ g : (ℕ → ℕ) → (ell2 →L[ℂ] ell2), Continuous g ∧
    (∀ y, ‖g y‖ ≤ 1 ∧ spectrum ℂ (g y) = {0}) ∧ ∀ y, y ∈ A ↔ g y ∈ HasHyp

/-- **Theorem A** for hyperinvariant subspaces: the upper bound. -/
def stmt_hyp_upper : Prop :=
  @AnalyticSet _ sot HasHyp ∧ @AnalyticSet _ sot (HasHyp ∩ QN) ∧
    ∀ R : ℝ, @AnalyticSet _ sot (HasHyp ∩ {T | ‖T‖ ≤ R}) ∧ @AnalyticSet _ sot (HasHyp ∩ QN ∩ {T | ‖T‖ ≤ R})

end FinInv.Tree
