import FinInv.Spec
import Mathlib.Order.Ideal
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Lean statements: continuous lattices of invariant subspaces on `ℓ²` (no proofs)

Paper: T. S. Tomar, "Continuous lattices of invariant subspaces" (version 3: Zenodo 10.5281/zenodo.25586428),
Theorem A(a): "Let `L` be a continuous lattice with a countable basis and at least two elements. […] There are a bounded
operator `T` on `X` with `σ(T) = Σ` and an isomorphism `f ↦ ℋ_f` of `L` onto `Lat T` such that all gaps of `Lat T` are
infinite-dimensional". Here `Σ ⊂ ℂ` is nonempty, compact and connected.

**What is stated.** This part of the theorem for the space `X = ℓ²` (`stmt_continuous_lattice`), and three special
cases:
* `stmt_ideals`: the lattice of ideals of a countable join-semilattice with a least element and at least two elements;
* `stmt_algebraic`: algebraic lattices with at least two elements and countably many compact elements;
* `stmt_lowerSets`: the lattice of all down-sets of a nonempty countable partially ordered set.

All statements of this file are proved: `continuous_lattice` in `FinInv/ContLatMain.lean`, the special cases in
`FinInv/ContLatCor.lean`, and `stmt_continuous_of_basis` in `FinInv/ContLatOrder.lean`.

**What is not stated.** Theorem A(a) also treats the spaces `ℓ^p`, `1 ≤ p < ∞`, and `c_0`, and says that `T` can be
chosen such that every isomorphism of `L` onto `Lat T` is a homeomorphism for the Lawson topology of `L` and the Wijsman
topology of `Lat T`, and such that every invariant subspace is the closed span of the orbit of one vector. These two
properties of `T` are in `FinInv/SpecContLatA.lean`, for `ℓ²`; the other spaces are left out, and so is Theorem A(b):
for `Σ = {0}` one matrix is sufficient for all these spaces.

**Credits.** This part of the theorem is proved in the paper; here it is formalized. The paper names, among others, the
following cases that were known before: finite lattices on `ℓ²`, for `Σ = {0}` (H. Liu and Q. Guo) and for every `Σ` (T.
S. Tomar, "Operators with finitely many invariant subspaces", Theorem 4.1); algebraic lattices with countably many
compact elements, on all these spaces, without a prescribed spectrum (H. Liu, Q. Guo and K. Deng) and for `Σ = {0}` (the
draft "atomic-join", which has no author's name, in the repository
`github.com/liushanshan999/invariant-subspace-lattices`); limits of inverse sequences of finite lattices with at least
two elements, with order-preserving surjections that preserve `0` and `1`, on `ℓ²` and for `Σ = {0}`, which include
these algebraic lattices (W. Yuan and Z. Ren, Hexagon 2612.04896); the interval `[0,1]` for `Σ = {0}` on `ℓ²` (the
Volterra operator); and the lattice with two elements with prescribed spectrum (Y. Lin; for `ℓ²` also the draft "Spectra
of transitive contractions and Halmos's third problem"). For `ℓ²` the statement is also contained in Theorem 1.1 of T.
S. Tomar, "Compact lattices of invariant subspaces", which is proved by a different method. The proof formalized here is
that of version 2 of the paper (Zenodo 10.5281/zenodo.25540224), with changes. It develops the construction of Liu and
Guo, which goes back to Claude (Anthropic), Hexagon 2612.00240.

Encoding choices.
* `WayBelow a b` (`a ≪ b`): every nonempty directed set `D` with `b ≤ sup D` has an element `d ≥ a`.
* `IsWayBelowBasis B`: for every `b` the set `{a ∈ B : a ≪ b}` is nonempty and directed and has the least upper bound
  `b`. `IsContinuousLattice L`: every `b` is the least upper bound of the elements way below `b`.
* The theorem assumes a countable basis (`HasCountableBasis L`). This implies that `L` is continuous.
* `Lat T` is the set of closed invariant subspaces, ordered by inclusion, and an isomorphism of lattices is an order
  isomorphism `L ≃o Lat T`. The gap of `a < b` is `ℋ_b ⊓ (ℋ_a)ᗮ`.
-/

namespace FinInv.ContLat

open ISP

universe u

section Order

variable {L : Type u} [CompleteLattice L]

/-- `a ≪ b`: every nonempty directed set `D` with `b ≤ sup D` contains an element `d` with `a ≤ d`. -/
def WayBelow (a b : L) : Prop :=
  ∀ D : Set L, D.Nonempty → DirectedOn (· ≤ ·) D → b ≤ sSup D → ∃ d ∈ D, a ≤ d

/-- `B` is a basis: for every `b` the set of the `a ∈ B` with `a ≪ b` is nonempty and directed with supremum `b`. -/
def IsWayBelowBasis (B : Set L) : Prop :=
  ∀ b : L, {a | a ∈ B ∧ WayBelow a b}.Nonempty ∧ DirectedOn (· ≤ ·) {a | a ∈ B ∧ WayBelow a b} ∧
    IsLUB {a | a ∈ B ∧ WayBelow a b} b

variable (L) in
/-- `L` is a continuous lattice: every `b` is the supremum of the elements way below `b`. -/
def IsContinuousLattice : Prop := ∀ b : L, IsLUB {a | WayBelow a b} b

variable (L) in
/-- `L` has a countable basis. -/
def HasCountableBasis : Prop := ∃ B : Set L, B.Countable ∧ IsWayBelowBasis B

end Order

/-- `L` is isomorphic to `Lat T` for an operator `T` on `ℓ²` with spectrum `Σ` and infinite-dimensional gaps. -/
def RealizedWith (L : Type u) [PartialOrder L] (Sig : Set ℂ) : Prop :=
  ∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧ ∃ e : L ≃o ↥(Lat T), ∀ a b, a < b →
    ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ)

/-- **Continuous lattices with a countable basis** (Theorem A(a) for `ℓ²`, without the statements on the topology and on
generating vectors). -/
def stmt_continuous_lattice : Prop :=
  ∀ (L : Type u) [CompleteLattice L] [Nontrivial L], HasCountableBasis L →
    ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig → RealizedWith L Sig

/-- A lattice with a countable basis is continuous; the elements way below `b` always form a directed set. -/
def stmt_continuous_of_basis : Prop :=
  ∀ (L : Type u) [CompleteLattice L], HasCountableBasis L →
    IsContinuousLattice L ∧ ∀ b : L, DirectedOn (· ≤ ·) {a | WayBelow a b}

/-- **Ideals of a countable join-semilattice** with a least element and at least two elements. -/
def stmt_ideals : Prop :=
  ∀ (J : Type u) [SemilatticeSup J] [OrderBot J] [Nontrivial J] [Countable J],
    ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig → RealizedWith (Order.Ideal J) Sig

/-- **Algebraic lattices** with at least two elements and countably many compact elements. -/
def stmt_algebraic : Prop :=
  ∀ (L : Type u) [CompleteLattice L] [Nontrivial L] [IsCompactlyGenerated L], {k : L | IsCompactElement k}.Countable →
    ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig → RealizedWith L Sig

/-- **Down-sets** of a nonempty countable partially ordered set. -/
def stmt_lowerSets : Prop :=
  ∀ (P : Type u) [PartialOrder P] [Nonempty P] [Countable P],
    ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig → RealizedWith (LowerSet P) Sig

end FinInv.ContLat
