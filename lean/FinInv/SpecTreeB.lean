import FinInv.SpecTreeUp

/-!
# Lean statements: Corollary B (no proofs)

T. S. Tomar, "Operators with invariant subspaces do not form a Borel set", **Corollary B**. "Let `𝒩` be the set of all
operators on `ℓ²` that have a nontrivial closed invariant subspace.

(a) There is no Borel map `f : 𝒩 → 𝒫` such that `f(T)` is a nontrivial element of `Lat T` for every `T ∈ 𝒩`.

(b) Let `𝒩_1, 𝒩_2, …` be Borel subsets of `𝒩`, or more generally coanalytic subsets. There is a quasinilpotent
operator in `𝒩` that does not belong to any of the sets `𝒩_k`.

(c) Let `𝒳` be an analytic set of transitive operators. There is a quasinilpotent transitive operator that is not
similar to any element of `𝒳`."

Here `𝒫` is the set of all orthogonal projections with the strong operator topology, and a closed subspace is identified
with the orthogonal projection onto it. An operator is transitive if it does not belong to `𝒩`, which is `HasInv` in
`FinInv/SpecTree.lean`. `QN`, `normTop` and `sot` are as in `FinInv/SpecTree.lean` and `FinInv/SpecTreeUp.lean`.

* `IsAn X`: the set `X` is analytic as in the paper, that is, its intersections with all balls `{T : ‖T‖ ≤ R}` are
  analytic for the strong operator topology. `IsCoAn X`: the complement of `X` is analytic in this sense.
* `Selects f`: for every `T ∈ 𝒩` the operator `f T` is an orthogonal projection, and the space of the vectors fixed by
  it is a nontrivial element of `Lat T`. For an orthogonal projection this space is its range.
* `stmt_corB_a`: **part (a)**. Let `t` be the norm topology or a coarser topology. There is no such map `f` that is
  measurable for the traces on `𝒩` of the Borel sets for `t`, and for the Borel sets of operators for the strong
  operator topology. The Borel sets of `𝒫` are the traces of these. In the paper `t` is the weak operator topology.
  For the norm topology there are more measurable maps, so the statement is stronger.
* `stmt_corB_b`: **part (b)**. Each of the sets may be coanalytic or a Borel set for the norm topology. The latter
  contains the Borel sets for all coarser topologies.
* `Similar T S`: there is a bounded operator `V` with a bounded inverse such that `T V = V S`. `stmt_corB_c`: **part
  (c)**, for a set `X` that is analytic in the sense of `IsAn`.

This file contains definitions and statements only. They are proved in `FinInv/TreeB.lean`.
-/

namespace FinInv.Tree

open ISP FinInv.CompLat MeasureTheory

/-- Analytic sets of operators. -/
def IsAn (X : Set (ell2 →L[ℂ] ell2)) : Prop := ∀ R : ℝ, @AnalyticSet _ sot (X ∩ {T | ‖T‖ ≤ R})

/-- Coanalytic sets of operators. -/
def IsCoAn (X : Set (ell2 →L[ℂ] ell2)) : Prop := IsAn Xᶜ

/-- The map assigns to every operator in `HasInv` a nontrivial closed invariant subspace. -/
def Selects (f : ↥HasInv → (ell2 →L[ℂ] ell2)) : Prop :=
  ∀ T : ↥HasInv, IsStarProjection (f T) ∧ ∃ M ∈ Lat (T : ell2 →L[ℂ] ell2), M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x, x ∈ M ↔ f T x = x

/-- **Corollary B(a).** -/
def stmt_corB_a : Prop :=
  ∀ t : TopologicalSpace (ell2 →L[ℂ] ell2), normTop ≤ t →
    ¬ ∃ f : ↥HasInv → (ell2 →L[ℂ] ell2),
      @Measurable _ _ (MeasurableSpace.comap Subtype.val (@borel _ t)) (@borel _ sot) f ∧ Selects f

/-- **Corollary B(b).** -/
def stmt_corB_b : Prop :=
  ∀ N : ℕ → Set (ell2 →L[ℂ] ell2),
    (∀ k, N k ⊆ HasInv ∧ (IsCoAn (N k) ∨ @MeasurableSet _ (borel (ell2 →L[ℂ] ell2)) (N k))) →
      ∃ T ∈ HasInv ∩ QN, ∀ k, T ∉ N k

/-- Similar operators. -/
def Similar (T S : ell2 →L[ℂ] ell2) : Prop :=
  ∃ V V' : ell2 →L[ℂ] ell2, V * V' = 1 ∧ V' * V = 1 ∧ T * V = V * S

/-- **Corollary B(c).** -/
def stmt_corB_c : Prop :=
  ∀ X : Set (ell2 →L[ℂ] ell2), IsAn X → (∀ S ∈ X, S ∉ HasInv) → ∃ T ∈ QN, T ∉ HasInv ∧ ∀ S ∈ X, ¬ Similar T S

end FinInv.Tree
