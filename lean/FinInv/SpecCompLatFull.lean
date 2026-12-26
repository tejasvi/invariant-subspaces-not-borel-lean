import FinInv.SpecCompLatRed

/-!
# Lean statement: compact lattices of invariant subspaces, the full theorem (no proofs)

Paper: T. S. Tomar, "Compact lattices of invariant subspaces", version 3.

* `polyWOT T`: the set `𝒲(T)`, the closure of the set of all polynomials in `T` in the weak operator topology. It is
  written out: an operator `B` belongs to `𝒲(T)` if for finitely many pairs `(x, y)` and `ε > 0` there is a polynomial
  `q` with `|⟨y, (B - q(T)) x⟩| < ε` for all these pairs.
* `stmt_theorem11_full`: **Theorem 1.1**. Let `X` be a compact ordered lattice with at least two elements, and let
  `Σ ⊂ ℂ` be nonempty, compact and connected. There is one operator `T` on `ℓ²` with the following properties:
  `σ(T) = Σ`; there is an order isomorphism of `X` onto `Lat T` that is a homeomorphism, and `ℋ_b ⊖ ℋ_a` has infinite
  dimension for `a < b`; every operator that commutes with `T` belongs to `𝒲(T)`; the only bounded idempotents that
  commute with `T` are `0` and `1`; `T` has no reducing subspaces except `0` and `ℓ²`.

The statement on idempotents is not in version 3 of the paper. A closed subspace `M` is *reducing* for `T` if `M` and
its orthogonal complement `Mᗮ` are invariant under `T`.

This file contains the definition and the statement only; `theorem11_full` in `FinInv/CompLatFull.lean` proves it. The
other definitions, the choices of the encoding and the credits for the earlier cases are in `FinInv/SpecCompLat.lean`.
According to the paper, the statements on the commutant and on reducing subspaces (Lemma 8.1, Propositions 8.2 and 8.3)
and their proofs there are those of W. Yuan and Z. Ren (Hexagon 2612.04896, Lemmas 5.5, 5.15 and 5.16), sometimes with
modifications. The proof on reducing subspaces in `FinInv/CompLatRed.lean` is a different one.
-/

namespace FinInv.CompLat

open ISP Polynomial

universe u

/-- The closure `𝒲(T)` of the polynomials in `T` in the weak operator topology. -/
def polyWOT {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →L[ℂ] H) : Set (H →L[ℂ] H) :=
  {B | ∀ (s : Finset (H × H)) (ε : ℝ), 0 < ε → ∃ q : ℂ[X], ∀ p ∈ s, ‖inner ℂ p.2 ((B - aeval T q) p.1)‖ < ε}

/-- **Theorem 1.1**, with a statement on idempotents. -/
def stmt_theorem11_full : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PartialOrder X] [Nontrivial X], IsCompactOrderedLattice X →
    ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig →
      ∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧
        (∃ e : X ≃o ↥(Lat T), @IsHomeomorph X ↥(Lat T) _ (strongLat T) e ∧
          ∀ a b, a < b → ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ)) ∧
        (∀ B : ell2 →L[ℂ] ell2, B * T = T * B → B ∈ polyWOT T) ∧
        (∀ E : ell2 →L[ℂ] ell2, E * E = E → E * T = T * E → E = 0 ∨ E = 1) ∧
        ∀ M : Submodule ℂ ell2, M ∈ Lat T → Mᗮ ∈ Lat T → M = ⊥ ∨ M = ⊤

end FinInv.CompLat
