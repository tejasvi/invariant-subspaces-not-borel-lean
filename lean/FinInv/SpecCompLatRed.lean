import FinInv.SpecCompLat

/-!
# Lean statement: compact lattices of invariant subspaces and reducing subspaces (no proofs)

Paper: T. S. Tomar, "Compact lattices of invariant subspaces", version 3.

* `stmt_theorem11_red`: **Theorem 1.1**, without the statement on the commutant. For a compact ordered lattice `X` with
  at least two elements and a nonempty, compact and connected set `Σ ⊂ ℂ` there is one operator `T` on `ℓ²` with
  `σ(T) = Σ`, with an order isomorphism of `X` onto `Lat T` that is a homeomorphism, and with infinite-dimensional
  spaces `ℋ_b ⊖ ℋ_a` for `a < b`. The only bounded idempotents that commute with `T` are `0` and `1`, and `T` has no
  reducing subspaces except `0` and `ℓ²`.

The statement on idempotents is not in version 3 of the paper, which says only that `T` has no reducing subspaces
except `0` and `ℓ²`. The latter follows from it, since the orthogonal projection onto a reducing subspace commutes with
`T`. A closed subspace `M` is *reducing* for `T` if `M` and its orthogonal complement `Mᗮ` are invariant under `T`. Here
this is written as `M ∈ Lat T` and `Mᗮ ∈ Lat T`.

This file contains the statement only; `theorem11_red` in `FinInv/CompLatRed.lean` proves it. The statement implies
`stmt_theorem11` of `FinInv/SpecCompLat.lean` (`theorem11_of_red`), where the definitions, the choices of the encoding
and the credits are. For the operators of W. Yuan and Z. Ren (Hexagon 2612.04896) the statement on reducing subspaces
was known before; the paper follows them there. For further known cases see the README. The proof in
`FinInv/CompLatRed.lean` is a different one.

**What is not stated.** The part of the last sentence of Theorem 1.1 on the commutant: "Every operator that commutes
with `T` belongs to `𝒲(T)`". It is contained in `stmt_theorem11_full` of `FinInv/SpecCompLatFull.lean`.
-/

namespace FinInv.CompLat

open ISP

universe u

/-- **Theorem 1.1**, without the statement on the commutant, and a statement on idempotents. -/
def stmt_theorem11_red : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PartialOrder X] [Nontrivial X], IsCompactOrderedLattice X →
    ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig →
      ∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧
        (∃ e : X ≃o ↥(Lat T), @IsHomeomorph X ↥(Lat T) _ (strongLat T) e ∧
          ∀ a b, a < b → ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ)) ∧
        (∀ E : ell2 →L[ℂ] ell2, E * E = E → E * T = T * E → E = 0 ∨ E = 1) ∧
        ∀ M : Submodule ℂ ell2, M ∈ Lat T → Mᗮ ∈ Lat T → M = ⊥ ∨ M = ⊤

end FinInv.CompLat
