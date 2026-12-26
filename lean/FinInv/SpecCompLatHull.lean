import FinInv.SpecCompLatRefl

/-!
# Lean statement: subsets that determine the algebra (no proofs)

Paper: T. S. Tomar, "Compact lattices of invariant subspaces", version 3, **Theorem 8.4**.

* `SplittingSet S`: "a subset `S` of `X` is *splitting* if there are `p, q ∈ X` with `p > 0` and `q < 1` such that
  `x ≥ p` or `x ≤ q` for every `x ∈ S`; otherwise `S` is *nonsplitting*".
* `LowerHemi S`: a family of sets `S(l) ⊆ X`, indexed by the points of a topological space `Λ`, such that for every open
  set `U ⊆ X` the set of the `l` with `S(l) ∩ U ≠ ∅` is open.
* `algOf e S`: the algebra of the bounded operators that leave `ℋ_a = e a` invariant for all `a ∈ S`.
* `stmt_theorem84`: **Theorem 8.4**, together with Theorem 1.1 and the statement on idempotents, for one operator `T`.
  Let `𝔖_0 ⊆ 𝔖_1 ⊆ …` be families of nonsplitting subsets of `X`, where `𝔖_n` is the set of the `S_n(l)`, `l ∈ Λ_n`,
  for a nonempty compact space `Λ_n` and a family `S_n` with the property `LowerHemi`. Then `T` can be chosen such
  that `Alg {ℋ_a : a ∈ S} = 𝒲(T)` for all `S` in the union of the `𝔖_n`.

**Differences from the paper.** There `𝔖_n` is a set of nonempty closed nonsplitting subsets of `X` that is compact
for the Hausdorff metric. This is the case in which `Λ_n = 𝔖_n` and `S_n(l) = l`: if `S` meets the open set `U`, then
so do all closed sets near `S` in the Hausdorff metric. Here the sets need not be closed. For `X` itself `Λ_n` is a
point, and for sets of three points one can take for `Λ_n` a compact set of triples. The paper assumes that `X` is
nonsplitting; this follows, since a subset of a splitting set is splitting.

This file contains the definitions and the statement only; `theorem84` in `FinInv/CompLatHull.lean` proves it. The other
definitions and further credits are in `FinInv/SpecCompLat.lean`, `FinInv/SpecCompLatFull.lean` and
`FinInv/SpecCompLatRefl.lean`. According to the paper, for `Σ = {0}`, inverse limits of finite lattices and countably
many sets `S` the theorem is contained in Theorem 4(2) of W. Yuan and Z. Ren (Hexagon 2612.04896), and splitting sets
are defined following them; for inverse limits of finite lattices their Lemma 5.13 plays the role of Lemmas 2.3 and
2.4(a).
-/

namespace FinInv.CompLat

open ISP

universe u v

/-- A splitting subset. -/
def SplittingSet {X : Type*} [PartialOrder X] (S : Set X) : Prop :=
  ∃ p q : X, ¬ IsBot p ∧ ¬ IsTop q ∧ ∀ x ∈ S, p ≤ x ∨ x ≤ q

/-- For every open `U` the set of the `l` such that `S l` meets `U` is open. -/
def LowerHemi {Λ X : Type*} [TopologicalSpace Λ] [TopologicalSpace X] (S : Λ → Set X) : Prop :=
  ∀ U : Set X, IsOpen U → IsOpen {l | (S l ∩ U).Nonempty}

/-- The operators that leave the spaces `e a`, `a ∈ S`, invariant. -/
def algOf {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {𝒩 : Set (Submodule ℂ H)} (e : X → ↥𝒩)
    (S : Set X) : Set (H →L[ℂ] H) :=
  {B | ∀ a ∈ S, ∀ x ∈ (e a : Submodule ℂ H), B x ∈ (e a : Submodule ℂ H)}

/-- **Theorem 8.4**, with Theorem 1.1. -/
def stmt_theorem84 : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PartialOrder X] [Nontrivial X], IsCompactOrderedLattice X →
    ∀ (Λ : ℕ → Type v) [∀ n, TopologicalSpace (Λ n)] [∀ n, CompactSpace (Λ n)] [∀ n, Nonempty (Λ n)]
      (S : ∀ n, Λ n → Set X), (∀ n, LowerHemi (S n)) → (∀ n l, ¬ SplittingSet (S n l)) →
      (∀ n l, ∃ l', S (n + 1) l' = S n l) →
    ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig →
      ∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧
        (∃ e : X ≃o ↥(Lat T), @IsHomeomorph X ↥(Lat T) _ (strongLat T) e ∧
          (∀ a b, a < b → ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ)) ∧
            ∀ n l, algOf e (S n l) = polyWOT T) ∧
        (∀ B : ell2 →L[ℂ] ell2, B * T = T * B → B ∈ polyWOT T) ∧
        (∀ E : ell2 →L[ℂ] ell2, E * E = E → E * T = T * E → E = 0 ∨ E = 1) ∧
        ∀ M : Submodule ℂ ell2, M ∈ Lat T → Mᗮ ∈ Lat T → M = ⊥ ∨ M = ⊤

end FinInv.CompLat
