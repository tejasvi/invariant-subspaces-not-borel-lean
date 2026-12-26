import FinInv.SpecCompLatFull

/-!
# Lean statements: reflexive operators (no proofs)

Paper: T. S. Tomar, "Compact lattices of invariant subspaces", version 3.

* `Splitting X`: `X` is the union of a proper principal filter and a proper principal ideal. "We say that a subset `S`
  of `X` is *splitting* if there are `p, q ∈ X` with `p > 0` and `q < 1` such that `x ≥ p` or `x ≤ q` for every
  `x ∈ S`", here for `S = X`. For a partially ordered set `p > 0` and `q < 1` are written as "`p` is not a least
  element" and "`q` is not a greatest element"; `splitting_iff` in `FinInv/CompLatRefl.lean` is the form with `⊥ < p`
  and `q < ⊤`.
* `algLat T`: the algebra `Alg Lat T` of the bounded operators that leave every closed invariant subspace of `T`
  invariant. The operator `T` is *reflexive* if `Alg Lat T = 𝒲(T)`. `stmt_polyWOT_subset`: `𝒲(T) ⊆ Alg Lat T` holds for
  every `T`.
* `stmt_theorem13a`: **Theorem 1.3(a)**. "If `X` is nonsplitting, then for every `Σ` the operator `T` in Theorem 1.1 can
  be chosen reflexive." All assertions are for one operator `T`: those of `stmt_theorem11_full`
  (`FinInv/SpecCompLatFull.lean`), with the statement on idempotents, which is not in version 3 of the paper, and
  `Alg Lat T = 𝒲(T)`.
* `stmt_theorem13b`: **Theorem 1.3(b)**. "Let `X` be splitting, and let `T` be an operator on a separable Hilbert
  space such that `Lat T` is order isomorphic to `X` and `ℋ₂ ⊖ ℋ₁` has infinite dimension for all `ℋ₁ ⊊ ℋ₂` in
  `Lat T`. Then `T` is not reflexive." Here the Hilbert space need not be separable, and `X` may be any partially
  ordered set.

This file contains definitions and statements only. `stmt_polyWOT_subset` and `stmt_theorem13b` are proved in
`FinInv/CompLatRefl.lean`. `stmt_theorem13a` is proved in `FinInv/CompLatHull.lean`. According to the paper, Theorem 1.3
for `Σ = {0}` and for inverse limits of finite lattices, and part (b), are due to W. Yuan and Z. Ren; the notion of a
splitting set is also theirs.
-/

namespace FinInv.CompLat

open ISP

universe u v

/-- `X` is the union of a proper principal filter and a proper principal ideal. -/
def Splitting (X : Type*) [PartialOrder X] : Prop := ∃ p q : X, ¬ IsBot p ∧ ¬ IsTop q ∧ ∀ x, p ≤ x ∨ x ≤ q

/-- The algebra `Alg Lat T`. -/
def algLat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) : Set (H →L[ℂ] H) :=
  {B | ∀ M ∈ Lat T, ∀ x ∈ M, B x ∈ M}

/-- `𝒲(T) ⊆ Alg Lat T`. -/
def stmt_polyWOT_subset : Prop :=
  ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H),
    polyWOT T ⊆ algLat T

/-- **Theorem 1.3(a)**, with a statement on idempotents. -/
def stmt_theorem13a : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PartialOrder X] [Nontrivial X], IsCompactOrderedLattice X → ¬ Splitting X →
    ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig →
      ∃ T : ell2 →L[ℂ] ell2, algLat T = polyWOT T ∧ spectrum ℂ T = Sig ∧
        (∃ e : X ≃o ↥(Lat T), @IsHomeomorph X ↥(Lat T) _ (strongLat T) e ∧
          ∀ a b, a < b → ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ)) ∧
        (∀ B : ell2 →L[ℂ] ell2, B * T = T * B → B ∈ polyWOT T) ∧
        (∀ E : ell2 →L[ℂ] ell2, E * E = E → E * T = T * E → E = 0 ∨ E = 1) ∧
        ∀ M : Submodule ℂ ell2, M ∈ Lat T → Mᗮ ∈ Lat T → M = ⊥ ∨ M = ⊤

/-- **Theorem 1.3(b).** -/
def stmt_theorem13b : Prop :=
  ∀ (X : Type u) [PartialOrder X], Splitting X →
    ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (e : X ≃o ↥(Lat T)),
      (∀ a b, a < b → ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ H) ⊓ (e a : Submodule ℂ H)ᗮ)) → algLat T ≠ polyWOT T

end FinInv.CompLat
