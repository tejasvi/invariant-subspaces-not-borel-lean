import FinInv.SpecContLatA
import Mathlib.Order.Completion
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Lean statements: compact lattices of invariant subspaces on `ℓ²` (no proofs)

Paper: T. S. Tomar, "Compact lattices of invariant subspaces", version 3.

* `IsCompactOrderedLattice X`: "By a *compact ordered lattice* we mean a compact metrizable space `X` with a closed
  partial order such that any two elements of `X` have a supremum and an infimum. We do not assume that the lattice
  operations are continuous."
* `stmt_theorem11`: **Theorem 1.1**, without its last sentence. "Let `X` be a compact ordered lattice with at least two
  elements, and let `Σ ⊂ ℂ` be nonempty, compact and connected. There exist a bounded operator `T` on `ℓ²` with
  `σ(T) = Σ` and a homeomorphism `a ↦ ℋ_a` of `X` onto `Lat T` such that `a ≤ b` if and only if `ℋ_a ⊆ ℋ_b`. For `a < b`
  the space `ℋ_b ⊖ ℋ_a` has infinite dimension."
* `stmt_corollary12`: **Corollary 1.2**. "Let `X` be a compact topological space with a partial order. There exist an
  operator `T` on `ℓ²` and an order isomorphism of `X` onto `Lat T` that is a homeomorphism if and only if `X` is a
  compact ordered lattice with at least two elements."
* `stmt_strongLat`: the topology of `Lat T` in this paper is the Wijsman topology of `FinInv/SpecContLatA.lean`.
* `stmt_functions`: the functions `χ_i` of Subsection 2.1.
* `stmt_step`: **Proposition 2.2**, (P1) to (P5), for given functions `χ_i`, so that it can be applied repeatedly.

This file contains statements only. They are proved in the files `FinInv/CompLat*.lean`: `theorem11` in `CompLatMain`,
`corollary12` in `CompLatCor`, `strongLat_eq` in `CompLatTop`, `functions` in `CompLatOrder` and `step` in
`CompLatStep`.

**What is not stated.** The last sentence of Theorem 1.1: "Every operator that commutes with `T` belongs to `𝒲(T)`, and
`T` has no reducing subspaces except `0` and `ℓ²`." It is stated in `FinInv/SpecCompLatFull.lean`, and the part on
reducing subspaces also in `FinInv/SpecCompLatRed.lean`. Also Property (P6) of Proposition 2.2, which the paper uses
only for function spaces, and property (2.2) of the `χ_i`, which it uses only for reflexive operators.

**Credits.** Among the cases of Theorem 1.1 that were known before, the paper names: the lattice with two elements
(Claude (Anthropic), Hexagon 2612.00240; with prescribed spectra Y. Lin and the draft "Spectra of transitive
contractions and Halmos's third problem", without the name of an author); the interval `[0,1]` (the Volterra operator);
finite lattices (H. Liu and Q. Guo); algebraic lattices with countably many compact elements, as ordered sets (H. Liu,
Q. Guo and K. Deng), and with the topology (the draft "countable-join", without the name of an author); inverse limits
of sequences of finite lattices, whose connecting maps are increasing surjections that preserve `0` and `1`, with the
topology (W. Yuan and Z. Ren); continuous lattices with a countable basis, and compact metrizable spaces with the
smallest possible order (T. S. Tomar). The increasing functions `χ_i` come from two results of Nachbin, and `ℒ(k, N)` is
the MacNeille completion of `Q`. For the sources of the construction see `FinInv/SpecCompLatStep.lean`.

Encoding choices.
* The topology of `Lat T` is the strong operator topology of the orthogonal projections, as in the paper:
  `strongLat T` is the coarsest topology such that `N ↦ P_N x` is continuous for every `x`.
* A homeomorphism that preserves the order in both directions is an order isomorphism that is a homeomorphism
  (`IsHomeomorph`).
* The functions are `χ_0, χ_1, …` instead of `χ_1, χ_2, …`. So `Below χ ε a b` (`a ⪯_ε b` in the paper) says that
  `χ_i(a) ≤ χ_i(b) + ε` for all `i` with `(i + 1) ε ≤ 1`.
* `Grid χ k N` is the set `Q` of the points `𝖦_t(z) = (⌊N χ_i(z) + t⌋)_{i < k}`, `z ∈ X`, `0 ≤ t < 1`. The lattice
  `ℒ(k, N)` is its MacNeille completion (completion by cuts), Mathlib's `DedekindCut`; an element `L` is given by the
  lower set `L.left ⊆ Q`, and the order is the inclusion of these sets. `pt χ k N t z` is `⟨z⟩_t`, the set of the
  `q ∈ Q` with `q ≤ 𝖦_t(z)`.
-/

namespace FinInv.CompLat

open ISP FinInv.ContLat

universe u

/-- A compact ordered lattice. -/
structure IsCompactOrderedLattice (X : Type u) [TopologicalSpace X] [PartialOrder X] : Prop where
  compact : CompactSpace X
  metrizable : TopologicalSpace.MetrizableSpace X
  closed : IsClosed {p : X × X | p.1 ≤ p.2}
  sup : ∀ a b : X, ∃ c, IsLUB {a, b} c
  inf : ∀ a b : X, ∃ c, IsGLB {a, b} c

section Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The orthogonal projection onto a closed invariant subspace. -/
noncomputable def latProj {T : H →L[ℂ] H} (N : ↥(Lat T)) : H →L[ℂ] H :=
  have _ : CompleteSpace (N : Submodule ℂ H) := N.2.1.completeSpace_coe
  (N : Submodule ℂ H).starProjection

/-- The strong operator topology of the projections, on `Lat T`. -/
@[instance_reducible]
noncomputable def strongLat (T : H →L[ℂ] H) : TopologicalSpace ↥(Lat T) :=
  TopologicalSpace.induced (fun (N : ↥(Lat T)) (x : H) => latProj N x) Pi.topologicalSpace

end Topology

/-- The strong operator topology on `Lat T` is the Wijsman topology. -/
def stmt_strongLat : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H),
    strongLat T = wijsman (Lat T)

/-- **Theorem 1.1**, without the statements on the commutant and on reducing subspaces. -/
def stmt_theorem11 : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PartialOrder X] [Nontrivial X], IsCompactOrderedLattice X →
    ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig →
      ∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧ ∃ e : X ≃o ↥(Lat T), @IsHomeomorph X ↥(Lat T) _ (strongLat T) e ∧
        ∀ a b, a < b → ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ)

/-- **Corollary 1.2**: the compact lattices `Lat T` of the operators on `ℓ²` are the compact ordered lattices with at
least two elements. -/
def stmt_corollary12 : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [PartialOrder X],
    (∃ T : ell2 →L[ℂ] ell2, ∃ e : X ≃o ↥(Lat T), @IsHomeomorph X ↥(Lat T) _ (strongLat T) e) ↔
      IsCompactOrderedLattice X ∧ Nontrivial X

section Step

variable {X : Type u}

/-- The functions `χ_i : X → [0, 1]` are continuous and increasing, they determine the order, and `χ_i(0) = 0` and
`χ_i(1) = 1`. -/
structure IsDetermining [TopologicalSpace X] [PartialOrder X] [BoundedOrder X] (χ : ℕ → X → ℝ) : Prop where
  cont : ∀ i, Continuous (χ i)
  mono : ∀ i, Monotone (χ i)
  bot : ∀ i, χ i ⊥ = 0
  top : ∀ i, χ i ⊤ = 1
  le : ∀ a b, (∀ i, χ i a ≤ χ i b) → a ≤ b

/-- `a ⪯_ε b`. -/
def Below (χ : ℕ → X → ℝ) (ε : ℝ) (a b : X) : Prop := ∀ i : ℕ, ((i : ℝ) + 1) * ε ≤ 1 → χ i a ≤ χ i b + ε

/-- The interval `[0, 1)`. -/
abbrev Shift : Type := ↥(Set.Ico (0 : ℝ) 1)

/-- The point `𝖦_t(z)`. -/
noncomputable def gridPt (χ : ℕ → X → ℝ) (k N : ℕ) (t : Shift) (z : X) : Fin k → ℕ := fun i => ⌊N * χ i z + t⌋₊

/-- The set `Q` of all points `𝖦_t(z)`. -/
def Grid (χ : ℕ → X → ℝ) (k N : ℕ) : Set (Fin k → ℕ) := {q | ∃ t z, gridPt χ k N t z = q}

/-- The lattice `ℒ(k, N)`. -/
abbrev FL (χ : ℕ → X → ℝ) (k N : ℕ) : Type := DedekindCut ↥(Grid χ k N)

/-- The element `⟨z⟩_t` of `ℒ(k, N)`. -/
noncomputable def pt (χ : ℕ → X → ℝ) (k N : ℕ) (t : Shift) (z : X) : FL χ k N :=
  DedekindCut.principal ⟨gridPt χ k N t z, t, z, rfl⟩

end Step

/-- There are functions `χ_i` that determine the order. -/
def stmt_functions : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [Lattice X] [BoundedOrder X] [Nontrivial X], IsCompactOrderedLattice X →
    ∃ χ : ℕ → X → ℝ, IsDetermining χ

/-- **Proposition 2.2**, (P1) to (P5). -/
def stmt_step : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [Lattice X] [BoundedOrder X], IsCompactOrderedLattice X →
    ∀ χ : ℕ → X → ℝ, IsDetermining χ → ∀ k N : ℕ, 1 ≤ k → 1 ≤ N → ∀ η : ℝ, 0 < η → η < 1 →
      ∃ k' N' : ℕ, 1 / η ≤ k' ∧ 1 / η ≤ N' ∧ ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (t : A → Shift)
        (φ : A → FL χ k' N' →o FL χ k N) (c : FL χ k' N' → A → X),
        (∀ α, φ α ⊥ = ⊥ ∧ φ α ⊤ = ⊤) ∧
        -- (P1)
        (∀ z s, ({α | φ α (pt χ k' N' s z) ≠ pt χ k N (t α) z}.ncard : ℝ) ≤ η * Fintype.card A) ∧
        -- (P2)
        (∀ L, ({α | φ α L ≠ pt χ k N (t α) (c L α)}.ncard : ℝ) ≤ η * Fintype.card A) ∧
        -- (P3)
        (∀ L z s, (L ≤ pt χ k' N' s z → ∀ α, Below χ η (c L α) z) ∧
          (pt χ k' N' s z ≤ L → ∀ α, Below χ η z (c L α))) ∧
        -- (P4)
        (∀ L α, φ α L = ⨅ L₁ : {L₁ // L ≤ L₁}, pt χ k N (t α) (c L₁ α)) ∧
        -- (P5)
        (∀ a b s s', pt χ k' N' s a ≤ pt χ k' N' s' b → Below χ η a b)

end FinInv.CompLat
