import FinInv.SpecContLat

/-!
# Lean statements: which meet-continuous lattices occur (no proofs)

Paper: T. S. Tomar, "Continuous lattices of invariant subspaces" (version 3: Zenodo 10.5281/zenodo.25586428).

* `stmt_theoremE`: **Theorem E**. "Let `L` be a meet-continuous lattice with at least two elements and with a countable
  join-dense subset. The following statements are equivalent. (i) `L` is isomorphic to `Lat T` for a bounded operator
  `T` on `ℓ²`. (ii) `L` is isomorphic to a complete lattice of closed subspaces of some Banach space. (iii) `L` is
  continuous." To these a fourth statement is added, from the text after the theorem: for every nonempty, compact and
  connected `Σ ⊂ ℂ` the operator in (i) can be chosen with the spectrum `Σ` and with infinite-dimensional gaps.
* `stmt_base`: **Lemma 12.2** (`lem:base`). "A continuous lattice has a countable basis if and only if it has a
  countable join-dense subset."
* `stmt_countable`: **Corollary F(b)**. "A countable meet-continuous lattice with at least two elements is isomorphic to
  `Lat T` for a bounded operator `T` on `ℓ²` if and only if it is algebraic." With a version for operators on complex
  Banach spaces. After the proof the paper states more: a countable meet-continuous lattice that is not algebraic has no
  representation on any Banach space. For complex spaces this follows from `stmt_theoremE` and
  `stmt_countable_algebraic`. The paper credits the operators for algebraic lattices to H. Liu, Q. Guo and K. Deng.
* `stmt_countable_algebraic`: the step of its proof that does not concern operators: a countable continuous lattice is
  algebraic.

**What is not stated.** The paper allows real Banach spaces in (ii) (Remark 12.4). Here all Banach spaces are complex.
In "`Lat T` for an operator on a Banach space" real spaces are also left out. The added statement in Theorem E contains
the spectrum and the gaps only. The other properties in Theorem A are not stated in this file; for the topology and the
generating vectors on `ℓ²` see `SpecContLatA.lean`. The spaces `ℓ^p`, `p ≠ 2`, and `c_0` are not stated; for Corollary
F(a) and (c) see `SpecContLatB.lean`.

Encoding choices (in addition to `FinInv/SpecContLat.lean`).
* `IsMeetContinuous L`: `a ⊓ sup D = sup {a ⊓ d : d ∈ D}` for every `a` and every nonempty directed set `D`.
* `IsJoinDense U`: every element is the least upper bound of a subset of `U`. The empty subset is allowed; its least
  upper bound is `⊥`.
* `IsRepresentation Y`, for a map `Y` from `L` into the subspaces of `X`: the `Y b` are closed, `Y b ≤ Y c` if and only
  if `b ≤ c`, and for every nonempty `M ⊆ L` the intersection of the `Y b`, `b ∈ M`, is `Y (inf M)` and their closed
  span is `Y (sup M)`. This is an isomorphism of `L` onto a complete lattice of closed subspaces of `X`, as in Section
  12 of the paper. It is not asked that `Y ⊥ = 0` or `Y ⊤ = X`.
* `LatB T` is the set of closed invariant subspaces of an operator on a normed space. `ISP.Lat` is defined for inner
  product spaces; `stmt_latB` says that the two sets are equal there.
* The Banach spaces in the equivalences are taken from an arbitrary universe `v`. So Theorem E says that a
  meet-continuous lattice with a countable join-dense subset that is not continuous has no representation on a complex
  Banach space in any universe.
* "Algebraic" is Mathlib's `IsCompactlyGenerated`.
-/

namespace FinInv.ContLat

open ISP

universe u v

section Order

variable {L : Type u} [CompleteLattice L]

variable (L) in
/-- `L` is meet-continuous. -/
def IsMeetContinuous : Prop :=
  ∀ (a : L) (D : Set L), D.Nonempty → DirectedOn (· ≤ ·) D → a ⊓ sSup D = ⨆ d ∈ D, a ⊓ d

/-- `U` is join-dense: every element is the supremum of a subset of `U`. -/
def IsJoinDense (U : Set L) : Prop := ∀ b : L, ∃ V ⊆ U, IsLUB V b

variable (L) in
/-- `L` has a countable join-dense subset. -/
def HasCountableJoinDense : Prop := ∃ U : Set L, U.Countable ∧ IsJoinDense U

end Order

/-- `Y` is an isomorphism of `L` onto a complete lattice of closed subspaces of `X`. -/
structure IsRepresentation {L : Type u} [CompleteLattice L] {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (Y : L → Submodule ℂ X) : Prop where
  closed : ∀ b, IsClosed (Y b : Set X)
  le_iff : ∀ b c, Y b ≤ Y c ↔ b ≤ c
  inf : ∀ M : Set L, M.Nonempty → Y (sInf M) = ⨅ b ∈ M, Y b
  sup : ∀ M : Set L, M.Nonempty → Y (sSup M) = (⨆ b ∈ M, Y b).topologicalClosure

/-- `L` has a representation on some complex Banach space in the universe `v`. -/
def HasRepresentation (L : Type u) [CompleteLattice L] : Prop :=
  ∃ (X : Type v) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X) (Y : L → Submodule ℂ X),
    IsRepresentation Y

/-- The closed invariant subspaces of an operator on a normed space. -/
def LatB {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : X →L[ℂ] X) : Set (Submodule ℂ X) :=
  {M | IsClosed (M : Set X) ∧ ∀ x ∈ M, T x ∈ M}

/-- On inner product spaces `LatB` is `ISP.Lat`. -/
def stmt_latB : Prop :=
  ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H), LatB T = Lat T

/-- `L` is isomorphic to `Lat T` for an operator on `ℓ²`. -/
def OccursOnEll2 (L : Type u) [PartialOrder L] : Prop := ∃ T : ell2 →L[ℂ] ell2, Nonempty (L ≃o ↥(Lat T))

/-- `L` is isomorphic to `Lat T` for an operator on some complex Banach space in the universe `v`. -/
def OccursOnBanach (L : Type u) [PartialOrder L] : Prop :=
  ∃ (X : Type v) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X) (T : X →L[ℂ] X),
    Nonempty (L ≃o ↥(LatB T))

/-- `L` is realized on `ℓ²` with every nonempty, compact and connected spectrum and with infinite-dimensional gaps. -/
def RealizedWithAll (L : Type u) [PartialOrder L] : Prop :=
  ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig → RealizedWith L Sig

/-- **Theorem E.** -/
def stmt_theoremE : Prop :=
  ∀ (L : Type u) [CompleteLattice L] [Nontrivial L], IsMeetContinuous L → HasCountableJoinDense L →
    List.TFAE [OccursOnEll2 L, RealizedWithAll L, HasRepresentation.{u, v} L, IsContinuousLattice L]

/-- **Lemma 12.2** (`lem:base`). -/
def stmt_base : Prop :=
  ∀ (L : Type u) [CompleteLattice L], IsContinuousLattice L → (HasCountableBasis L ↔ HasCountableJoinDense L)

/-- A countable continuous lattice is algebraic. -/
def stmt_countable_algebraic : Prop :=
  ∀ (L : Type u) [CompleteLattice L] [Countable L], IsContinuousLattice L → IsCompactlyGenerated L

/-- **Corollary F(b)**, with a version for operators on complex Banach spaces. -/
def stmt_countable : Prop :=
  ∀ (L : Type u) [CompleteLattice L] [Nontrivial L] [Countable L], IsMeetContinuous L →
    List.TFAE [OccursOnEll2 L, RealizedWithAll L, OccursOnBanach.{u, v} L, IsCompactlyGenerated L]

end FinInv.ContLat
