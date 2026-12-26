import FinInv.SpecCompLatHull

/-!
# Lean statement: abelian Kadison-Singer algebras (no proofs)

Paper: T. S. Tomar, "Compact lattices of invariant subspaces", version 3, **Corollary 1.4**.

* `latOf 𝒜`: the closed subspaces that are invariant under all operators in the set `𝒜`. `algL 𝓛`: the bounded operators
  that leave all subspaces in the set `𝓛` invariant. The set `algL 𝓛` is always an algebra (`algSub` in
  `FinInv/CompLatKSa.lean`).
* `ReflexiveAlg 𝒜`: `𝒜 = Alg Lat 𝒜`. `diagOf 𝒜`: the set `𝒜 ∩ 𝒜*`.
* `KadisonSinger 𝒜`: "an algebra `𝒜` of bounded operators on a Hilbert space that is *reflexive*, that is,
  `𝒜 = Alg Lat 𝒜`, and maximal among the reflexive algebras `𝒟` with `𝒟 ∩ 𝒟* = 𝒜 ∩ 𝒜*`". That `𝒜` is an algebra need not
  be assumed, since it follows from `𝒜 = Alg Lat 𝒜`.
* `ntLat T`: the closed invariant subspaces of `T` except `0` and the whole space.
* `stmt_corollary14`: **Corollary 1.4**. "Let `Z` be a compact metrizable space with at least three points. There is a
  quasinilpotent operator `T` on `ℓ²` such that the nontrivial closed invariant subspaces of `T` are pairwise
  incomparable and form a space homeomorphic to `Z`, and `𝒲(T)` is an abelian Kadison-Singer algebra with
  `𝒲(T) ∩ 𝒲(T)* = ℂ 1`. If `ℋ₁, ℋ₂, ℋ₃` are three different nontrivial closed invariant subspaces of `T`, then
  `𝒲(T) = Alg {ℋ₁, ℋ₂, ℋ₃}`; two of them never suffice."

Encoding: "quasinilpotent" is `σ(T) = {0}`; a homeomorphism of `Z` onto the set of the nontrivial closed invariant
subspaces, with the topology of `Lat T`, is a topological embedding of `Z` into `Lat T` with this set as its range. In
the last statement the two subspaces may be equal. `A ∈ 𝒜*` is written as "the adjoint of `A` is in `𝒜`". "Maximal"
means that a reflexive algebra `𝒟 ⊇ 𝒜` with `𝒟 ∩ 𝒟* = 𝒜 ∩ 𝒜*` is equal to `𝒜`.

The paper cites L. Ge and W. Yuan for the notion of a Kadison-Singer algebra. W. Wu and W. Yuan asked whether there are
abelian ones apart from examples on `ℂ²`. According to the paper, the corollary for zero-dimensional `Z` is due to W.
Yuan and Z. Ren (Theorem 8 in Hexagon 2612.04896), and the proof is adapted from theirs.

This file contains definitions and the statement only; `corollary14` in `FinInv/CompLatKSb.lean` proves it.
-/

namespace FinInv.CompLat

open ISP

universe u

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The closed subspaces that are invariant under all operators in `𝒜`. -/
def latOf (𝒜 : Set (H →L[ℂ] H)) : Set (Submodule ℂ H) :=
  {M | IsClosed (M : Set H) ∧ ∀ A ∈ 𝒜, ∀ x ∈ M, A x ∈ M}

/-- The bounded operators that leave all subspaces in `𝓛` invariant. -/
def algL (𝓛 : Set (Submodule ℂ H)) : Set (H →L[ℂ] H) := {B | ∀ M ∈ 𝓛, ∀ x ∈ M, B x ∈ M}

/-- `𝒜 = Alg Lat 𝒜`. -/
def ReflexiveAlg (𝒜 : Set (H →L[ℂ] H)) : Prop := algL (latOf 𝒜) = 𝒜

/-- The set `𝒜 ∩ 𝒜*`. -/
noncomputable def diagOf [CompleteSpace H] (𝒜 : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {A | A ∈ 𝒜 ∧ ContinuousLinearMap.adjoint A ∈ 𝒜}

/-- A Kadison-Singer algebra. -/
def KadisonSinger [CompleteSpace H] (𝒜 : Set (H →L[ℂ] H)) : Prop :=
  ReflexiveAlg 𝒜 ∧ ∀ 𝒟 : Set (H →L[ℂ] H), ReflexiveAlg 𝒟 → 𝒜 ⊆ 𝒟 → diagOf 𝒟 = diagOf 𝒜 → 𝒟 = 𝒜

/-- The nontrivial closed invariant subspaces. -/
def ntLat (T : H →L[ℂ] H) : Set (Submodule ℂ H) := {M | M ∈ Lat T ∧ M ≠ ⊥ ∧ M ≠ ⊤}

end Defs

/-- **Corollary 1.4.** -/
def stmt_corollary14 : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z],
    (∃ a b c : Z, a ≠ b ∧ a ≠ c ∧ b ≠ c) → ∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = {0} ∧
      (∃ f : Z → ↥(Lat T), @Topology.IsEmbedding Z ↥(Lat T) _ (strongLat T) f ∧
        Set.range (fun z => (f z : Submodule ℂ ell2)) = ntLat T) ∧
      (∀ M ∈ ntLat T, ∀ N ∈ ntLat T, M ≤ N → M = N) ∧
      KadisonSinger (polyWOT T) ∧ (∀ A ∈ polyWOT T, ∀ B ∈ polyWOT T, A * B = B * A) ∧
      diagOf (polyWOT T) = Set.range (fun c : ℂ => c • (1 : ell2 →L[ℂ] ell2)) ∧
      (∀ M₁ ∈ ntLat T, ∀ M₂ ∈ ntLat T, ∀ M₃ ∈ ntLat T, M₁ ≠ M₂ → M₁ ≠ M₃ → M₂ ≠ M₃ →
        algL {M₁, M₂, M₃} = polyWOT T) ∧
      ∀ M₁ ∈ ntLat T, ∀ M₂ ∈ ntLat T, algL {M₁, M₂} ≠ polyWOT T

end FinInv.CompLat
