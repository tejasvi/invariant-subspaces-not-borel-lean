import FinInv.SpecCompLatKS
import Mathlib.Topology.MetricSpace.Polish

/-!
# Lean statements: operators with a prescribed space of invariant subspaces (no proofs)

Paper: T. S. Tomar, "Operators with a prescribed space of invariant subspaces", version 2 (Zenodo, all versions:
10.5281/zenodo.25548934). Theorem 1.3 and Corollary 1.4 are in `FinInv/SpecSpaceKS.lean` and
`FinInv/SpecSpaceKSSets.lean`.

* `stmt_theorem11`: **Theorem 1.1**. "Let `Z` be a Polish space, let `o` and `ω` be two distinct points of `Z`, and
  let `Σ ⊂ ℂ` be nonempty, compact and connected. There are a bounded operator `T` on `ℓ²` with `σ(T) = Σ` and a
  homeomorphism `a ↦ ℋ_a` of `Z` onto `Lat T` such that `ℋ_o = 0`, `ℋ_ω = ℓ²` and `ℋ_a ∩ ℋ_b = 0`,
  `closure (ℋ_a + ℋ_b) = ℓ²` for all `a ≠ b` in `Z \ {o, ω}`. For `a ∈ Z \ {o, ω}` the space `ℋ_a` has infinite
  dimension and infinite codimension."
* `stmt_corollary12a`: **Corollary 1.2(a)**. "A topological space is homeomorphic to `Lat T` for an operator `T` on
  `ℓ²` if and only if it is a Polish space with at least two points."
* `stmt_corollary12b`: **Corollary 1.2(b)**. "For every Polish space `Y`, empty or not, there is an operator `T` on
  `ℓ²` such that the set of the nontrivial closed invariant subspaces of `T` is homeomorphic to `Y`."
* `stmt_exhaustion`: the topological preparations in Section 2 of the paper, with **Lemma 2.1**: a compact metric
  space `X` that contains `Z` as a dense subspace, and compact sets `F_0 ⊆ F_1 ⊆ ⋯` with the union `X \ Z` such that
  for every `a ∈ Z` there are infinitely many `p` with `d(a, F_p) ≥ 2^{-p-2}`. This inequality is written as
  `2^{-p-2} ≤ d(a, y)` for all `y ∈ F_p`; it is true if `F_p` is empty.
* `stmt_polish_lat`: "Hence `Lat T` is a Polish space", for an operator on a separable Hilbert space.

**Credits.** According to the paper, some cases of Theorem 1.1 were known. For `Z = {o, ω}` it says that there is an
operator with spectrum `Σ` and without nontrivial closed invariant subspaces (Claude (Anthropic), Hexagon 2612.00240;
for prescribed spectra Y. Lin and the draft "Spectra of transitive contractions and Halmos's third problem", which has
no author's name). For finite `Z` it is contained in Theorem A of T. S. Tomar, "Continuous lattices of invariant
subspaces", and for `Σ = {0}` in the theorem of H. Liu and Q. Guo; for compact zero-dimensional `Z` and `Σ = {0}` it is
contained in Theorem 4 of W. Yuan and Z. Ren (Hexagon 2612.04896).

**The order.** The paper "Compact lattices of invariant subspaces", version 3, describes this theorem as the
realization of all Polish spaces with at least two points "with the smallest possible order": `o` is the least
element, `ω` is the greatest element, and any two other elements are incomparable. This order is not mentioned in
`stmt_theorem11`, but it follows from the statement on the intersections: if `a ≠ b` are different from `o` and `ω`
and `ℋ_a ⊆ ℋ_b`, then `ℋ_a = 0 = ℋ_o`. For compact `Z` this order is closed, and `Z` with this order is a compact
ordered lattice. So for compact `Z` the theorem is a special case of Theorem 1.1 of that paper (`theorem11` in
`FinInv/CompLatMain.lean`).

Encoding: `Lat T` is the set of the closed invariant subspaces and `strongLat T` is the strong operator topology of
the orthogonal projections (`FinInv/SpecCompLat.lean`); `ntLat T` is the set of the nontrivial ones
(`FinInv/SpecCompLatKS.lean`). A homeomorphism of `Y` onto a subset of `Lat T` is a topological embedding of `Y` into
`Lat T` with this range. The codimension of `ℋ_a` is the dimension of its orthogonal complement.

This file contains statements only. `stmt_exhaustion` is proved in `FinInv/SpaceExh.lean` and `stmt_polish_lat` in
`FinInv/SpacePolish.lean`. The other statements are proved in `FinInv/SpaceMain.lean`: `theorem11`, `corollary12a` and
`corollary12b`.
-/

namespace FinInv.Space

open ISP FinInv.CompLat Filter

universe u

/-- **Theorem 1.1.** -/
def stmt_theorem11 : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] [PolishSpace Z] (o ω : Z), o ≠ ω →
    ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig →
      ∃ (T : ell2 →L[ℂ] ell2) (e : Z ≃ ↥(Lat T)), spectrum ℂ T = Sig ∧
        @IsHomeomorph Z ↥(Lat T) _ (strongLat T) e ∧
        (e o : Submodule ℂ ell2) = ⊥ ∧ (e ω : Submodule ℂ ell2) = ⊤ ∧
        (∀ a b, a ≠ b → a ≠ o → a ≠ ω → b ≠ o → b ≠ ω → (e a : Submodule ℂ ell2) ⊓ (e b : Submodule ℂ ell2) = ⊥ ∧
          ((e a : Submodule ℂ ell2) ⊔ (e b : Submodule ℂ ell2)).topologicalClosure = ⊤) ∧
        ∀ a, a ≠ o → a ≠ ω → ¬ FiniteDimensional ℂ ↥(e a : Submodule ℂ ell2) ∧
          ¬ FiniteDimensional ℂ ↥((e a : Submodule ℂ ell2)ᗮ)

/-- **Corollary 1.2(a).** -/
def stmt_corollary12a : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z],
    (∃ (T : ell2 →L[ℂ] ell2) (e : Z ≃ ↥(Lat T)), @IsHomeomorph Z ↥(Lat T) _ (strongLat T) e) ↔
      PolishSpace Z ∧ Nontrivial Z

/-- **Corollary 1.2(b).** -/
def stmt_corollary12b : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [PolishSpace Y],
    ∃ (T : ell2 →L[ℂ] ell2) (f : Y → ↥(Lat T)), @Topology.IsEmbedding Y ↥(Lat T) _ (strongLat T) f ∧
      Set.range (fun y => (f y : Submodule ℂ ell2)) = ntLat T

/-- A compact metric space that contains `Z` as a dense subspace, and **Lemma 2.1**. -/
def stmt_exhaustion : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] [PolishSpace Z],
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (i : Z → X) (F : ℕ → Set X),
      Topology.IsEmbedding i ∧ DenseRange i ∧ (∀ p, IsCompact (F p)) ∧ Monotone F ∧ ⋃ p, F p = (Set.range i)ᶜ ∧
        ∀ a : Z, ∃ᶠ p in atTop, ∀ y ∈ F p, (1 / 2 : ℝ) ^ (p + 2) ≤ dist (i a) y

/-- `Lat T` is a Polish space. -/
def stmt_polish_lat : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (T : H →L[ℂ] H), @PolishSpace ↥(Lat T) (strongLat T)

end FinInv.Space
