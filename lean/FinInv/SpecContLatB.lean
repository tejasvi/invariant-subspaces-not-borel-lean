import FinInv.SpecContLatE
import FinInv.SpecContLatA
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Lean statements: completely distributive lattices, chains, open subsets, and a lattice that does not occur (no proofs)

Paper: T. S. Tomar, "Continuous lattices of invariant subspaces" (version 3: Zenodo 10.5281/zenodo.25586428).

* `stmt_not_occurring`: **Corollary F(c)**. "There is a countable distributive complete lattice that is not isomorphic
  to `Lat T` for any bounded operator `T` on any Banach space."
* `stmt_opens`: the lattice of open subsets of a nonempty second countable Hausdorff space `S`. It is isomorphic to
  `Lat T` for an operator on `ℓ²` if and only if it is isomorphic to `Lat T` for an operator on some Banach space, and
  if and only if `S` is locally compact. This is Corollary F(a) for second countable spaces, with its last sentence
  ("If `S` is second countable but not locally compact, then this lattice is not isomorphic to `Lat T` for any bounded
  operator `T` on any Banach space"). It contains the first half of Corollary D(b): the open subsets of a nonempty
  second countable locally compact Hausdorff space.
* `stmt_corollaryFa`: the first sentence of **Corollary F(a)**: "Let `S` be a nonempty Hausdorff space that is second
  countable, metrizable or locally compact. The lattice of open subsets of `S` is isomorphic to `Lat T` for a bounded
  operator `T` on `ℓ²` if and only if `S` is locally compact and second countable."
* `stmt_theoremB`: **Theorem B**. "Let `L` be a completely distributive lattice with at least two elements. The
  following statements are equivalent. (i) `L` is isomorphic to `Lat T` for a bounded operator `T` on `ℓ²`. (ii) There
  are a separable Banach space `X` and a map `b ↦ X_b` from `L` into the set of closed subspaces of `X` such that
  `X_b ⊆ X_c` if and only if `b ≤ c`. (iii) `L` has a countable basis."
* `stmt_corollaryC`: **Corollary C**. "A totally ordered set is isomorphic to `Lat T` for a bounded operator `T` on
  `ℓ²` if and only if it is isomorphic to a compact subset of `ℝ` with at least two elements."
* `stmt_completelyDistrib`: Mathlib's completely distributive lattices are completely distributive in the sense used
  here.

**Not stated.** Corollary D(a), on ideals of C*-algebras; and the versions of these results for `ℓ^p` and `c_0`. For the
second half of Corollary D(b), on `Lat T*`, see `FinInv/SpecContLatD.lean`. As in the paper, the Banach spaces in these
results are complex.

**Stronger than the paper's wording.** The lists in `stmt_theoremB` and `stmt_opens` also contain
`FullyRealizedWithAll`: for every nonempty compact connected `Σ` there is an operator with spectrum `Σ` that has all
properties in Theorem A(a). In `stmt_not_occurring` the lattice has no representation (`HasRepresentation`) on any
complex Banach space, so it is not isomorphic to a complete lattice of closed subspaces of such a space.

**Credits.** The results are proved in the paper; here they are formalized. The paper names the following earlier
results on Theorem B and Corollaries C and F(a). H. Liu, Q. Guo and K. Deng proved the cases of algebraic chains and of
lattices of down-sets, for operators on separable Banach spaces. That a totally ordered `Lat T`, for an operator `T` on
`ℓ²`, is isomorphic to a compact subset of `ℝ` is well known from the theory of nests (K. R. Davidson, "Nest algebras").
For commuting projections in place of the invariant subspaces of an operator, W. Arveson characterized the complete
distributive lattices that occur ("Operator algebras and invariant subspaces", Section 3.4). The lemma on completely
distributive lattices in the proof of Theorem B is due to G. N. Raney; compare W. E. Longstaff, "Strongly reflexive
lattices". That the lattice of open subsets of a Hausdorff space is continuous if and only if the space is locally
compact is well known (G. Gierz et al., "Continuous lattices and domains", Chapter V), and so is the fact that a locally
compact Hausdorff space with a countable network is second countable (R. Engelking, "General topology", Section 3.3).
For a preprint of Z. He on maximal nests, which was removed from Zenodo, and for earlier results on chains see the
paper.

Encoding choices (in addition to `FinInv/SpecContLat.lean`, `FinInv/SpecContLatE.lean` and
`FinInv/SpecContLatA.lean`).
* `IsCompletelyDistributive L`: `inf_i sup F_i = sup_φ inf_i φ(i)` for every family of nonempty subsets `F_i` of `L`,
  where `φ` runs through the choice functions; this is the definition in the paper. The index sets are types in the
  universe of `L`. This is no restriction: both sides depend only on the set of the subsets `F_i`.
* `HasSeparableEmbedding L` is (ii) of Theorem B.
* The Banach spaces are taken from an arbitrary universe `v`. In `stmt_not_occurring` the lattice could depend on `v`;
  in the proof it does not.
* The lattice of open subsets is Mathlib's `TopologicalSpace.Opens S`, ordered by inclusion. A subset of `ℝ` has the
  order of `ℝ`.
-/

namespace FinInv.ContLat

open ISP TopologicalSpace

universe u v

/-- `L` is completely distributive. -/
def IsCompletelyDistributive (L : Type u) [CompleteLattice L] : Prop :=
  ∀ (ι : Type u) (F : ι → Set L), (∀ i, (F i).Nonempty) → ⨅ i, sSup (F i) = ⨆ φ : ∀ i, ↥(F i), ⨅ i, (φ i : L)

/-- There are a separable complex Banach space in the universe `v` and closed subspaces `Y b`, `b ∈ L`, with
`Y b ≤ Y c` if and only if `b ≤ c`. -/
def HasSeparableEmbedding (L : Type u) [PartialOrder L] : Prop :=
  ∃ (X : Type v) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X) (_ : SeparableSpace X)
    (Y : L → Submodule ℂ X), (∀ b, IsClosed (Y b : Set X)) ∧ ∀ b c, Y b ≤ Y c ↔ b ≤ c

/-- `L` is realized on `ℓ²`, with all properties in Theorem A(a), for every nonempty, compact and connected spectrum. -/
def FullyRealizedWithAll (L : Type u) [PartialOrder L] : Prop :=
  ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig → FullyRealizedWith L Sig

/-- **Corollary F(c).** -/
def stmt_not_occurring : Prop :=
  ∃ (L : Type) (_ : CompleteLattice L), Countable L ∧ (∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ∧
    ¬ OccursOnBanach.{0, v} L ∧ ¬ HasRepresentation.{0, v} L

/-- **Open subsets** of a nonempty second countable Hausdorff space. -/
def stmt_opens : Prop :=
  ∀ (S : Type u) [TopologicalSpace S] [Nonempty S] [T2Space S] [SecondCountableTopology S],
    List.TFAE [OccursOnEll2 (Opens S), FullyRealizedWithAll (Opens S), OccursOnBanach.{u, v} (Opens S),
      LocallyCompactSpace S]

/-- **Corollary F(a)**, first sentence. -/
def stmt_corollaryFa : Prop :=
  ∀ (S : Type u) [TopologicalSpace S] [Nonempty S] [T2Space S],
    SecondCountableTopology S ∨ MetrizableSpace S ∨ LocallyCompactSpace S →
      (OccursOnEll2 (Opens S) ↔ LocallyCompactSpace S ∧ SecondCountableTopology S)

/-- **Theorem B.** -/
def stmt_theoremB : Prop :=
  ∀ (L : Type u) [CompleteLattice L] [Nontrivial L], IsCompletelyDistributive L →
    List.TFAE [OccursOnEll2 L, FullyRealizedWithAll L, HasSeparableEmbedding.{u, v} L, HasCountableBasis L]

/-- **Corollary C.** -/
def stmt_corollaryC : Prop :=
  ∀ (L : Type u) [LinearOrder L],
    OccursOnEll2 L ↔ ∃ K : Set ℝ, IsCompact K ∧ K.Nontrivial ∧ Nonempty (L ≃o ↥K)

/-- Mathlib's completely distributive lattices satisfy `IsCompletelyDistributive`. -/
def stmt_completelyDistrib : Prop := ∀ (L : Type u) [CompletelyDistribLattice L], IsCompletelyDistributive L

end FinInv.ContLat
