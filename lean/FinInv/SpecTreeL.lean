import FinInv.SpecTree
import FinInv.SpecCompLatRefl

/-!
# Lean statements: operators whose invariant subspaces are a finite lattice and the branches of a tree (no proofs)

T. S. Tomar, "Operators with invariant subspaces do not form a Borel set", section "Trees", **Theorem E**. For a tree
`τ` of finite sequences of natural numbers let `[τ]` be the set of its infinite branches. For a finite lattice `L` with
the least element `⊥` and the greatest element `⊤ ≠ ⊥` let `L ⊔ [τ]` be the disjoint union, where every branch is
between `⊥` and `⊤` and is not comparable with any other element. The theorem is, in this notation: "There is a map
`τ ↦ T_τ` from the set of all trees to the set of all quasinilpotent contractions on `ℓ²`, continuous for the operator
norm, such that the following holds for every `τ` and `T = T_τ`.

(a) There is an isomorphism `z ↦ H_z` of the lattice `L ⊔ [τ]` onto `Lat T`. The map `x ↦ H_x` is a homeomorphism of
`[τ]` onto a closed subset of `Lat T`, for the strong operator topology of the orthogonal projections. If `z < z'`,
then `H_{z'} ⊖ H_z` has infinite dimension.

(b) Every bounded operator that commutes with `T` is the limit of a sequence of polynomials in `T` for the strong
operator topology. In particular, every element of `Lat T` is hyperinvariant.

(c) Let `s ∈ ℕ^ℕ`. If the three sequences `x_i = (i)⌢s`, `i = 0, 1, 2`, belong to `[τ]`, then
`Alg {H_{x_0}, H_{x_1}, H_{x_2}} = 𝒲(T)`, and in particular `T` is reflexive."

* `Un L V`: the disjoint union of `L` and `V` with this order.
* `nod x k`: the node of the finite sequence `(x 0, …, x (k - 1))`. As in `FinInv/SpecTree.lean` the nodes are the
  natural numbers, `0` is the empty sequence, and `pair p i + 1` is the sequence `p` continued by `i`.
* `Brs S`: the set of all sequences `x` such that all nodes `nod x k` belong to `S`, with the topology of the Baire
  space. Here `S : ℕ → Bool` can be any set of nodes. If `S` is not a tree, let `S°` be the set of all nodes in `S`
  whose initial segments all belong to `S`. Then `S°` is a tree or empty, and `Brs S = [S°]`. So `Lat T_S` is
  isomorphic to `L ⊔ [S°]`, and to `L` if the node `0` does not belong to `S`.
* `PartA`: the second and the third assertion in (a). The isomorphism `e` is an isomorphism of ordered sets, and it
  preserves the lattice operations. In `Lat T` the infimum of two subspaces is their intersection, and the supremum is
  the closure of their sum.
* `PartB`, `PartC`: the parts (b) and (c). `𝒲(T)` (`polyWOT T`) is the closure of the polynomials in `T` for the weak
  operator topology, and `algLat T` is `Alg Lat T`, so the last equation in `PartC` says that `T` is reflexive.
* `stmt_treeL_a`, `stmt_treeL_ab`, `stmt_treeL`: the theorem for all sets `S` of nodes, with the parts (a), with (a)
  and (b), and with all parts. In the last one the isomorphism is the same in (a) and (c).
* `Tr`, `brT`: the set of all trees as sets of finite sequences, with the product topology, and the set of the
  infinite branches of a tree. `stmt_treeL_paper_ab`, `stmt_treeL_paper`: the theorem for trees.

This file contains definitions and statements, and the proof that `Un L V` is an ordered set. `stmt_treeL_a`,
`stmt_treeL_ab` and `stmt_treeL_paper_ab` are proved in `FinInv/TreeLMain.lean`, `stmt_treeL` and `stmt_treeL_paper` in
`FinInv/TreeLMainC.lean`.
-/

namespace FinInv.TreeL

open ISP FinInv.CompLat Polynomial Filter Topology

universe u v

/-- The disjoint union of a lattice and a set. -/
inductive Un (L : Type u) (V : Type v) : Type (max u v)
  /-- The elements of the lattice. -/
  | el (a : L) : Un L V
  /-- The elements of the set. -/
  | br (x : V) : Un L V

section Order

variable {L : Type u} [Lattice L] [BoundedOrder L] {V : Type v}

/-- The order: the elements of the set are between `⊥` and `⊤`. -/
def Un.Le : Un L V → Un L V → Prop
  | .el a, .el b => a ≤ b
  | .el a, .br _ => a = ⊥
  | .br _, .el b => b = ⊤
  | .br x, .br y => x = y

/-- The disjoint union as an ordered set. -/
instance Un.partialOrder [Nontrivial L] : PartialOrder (Un L V) where
  le := Un.Le
  le_refl
    | .el a => le_refl a
    | .br x => Eq.refl x
  le_trans
    | .el a, .el b, .el c => fun (h : a ≤ b) (h' : b ≤ c) => h.trans h'
    | .el a, .el b, .br _ => fun (h : a ≤ b) (h' : b = ⊥) => le_bot_iff.1 (h.trans h'.le)
    | .el a, .br _, .el c => fun (h : a = ⊥) (_ : c = ⊤) => h.le.trans bot_le
    | .el a, .br _, .br _ => fun (h : a = ⊥) _ => h
    | .br _, .el b, .el c => fun (h : b = ⊤) (h' : b ≤ c) => top_le_iff.1 (h.ge.trans h')
    | .br _, .el b, .br _ => fun (h : b = ⊤) (h' : b = ⊥) => absurd (h'.symm.trans h) bot_ne_top
    | .br _, .br _, .el c => fun _ (h' : c = ⊤) => h'
    | .br x, .br y, .br z => fun (h : x = y) (h' : y = z) => h.trans h'
  le_antisymm
    | .el a, .el b => fun (h : a ≤ b) (h' : b ≤ a) => congrArg Un.el (le_antisymm h h')
    | .el a, .br _ => fun (h : a = ⊥) (h' : a = ⊤) => absurd (h.symm.trans h') bot_ne_top
    | .br _, .el b => fun (h : b = ⊤) (h' : b = ⊥) => absurd (h'.symm.trans h) bot_ne_top
    | .br x, .br y => fun (h : x = y) _ => congrArg Un.br h

end Order

/-- The node of a finite initial segment of `x`. -/
def nod (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.pair (nod x k) (x k) + 1

/-- The infinite branches of `S`. -/
def Brs (S : ℕ → Bool) : Set (ℕ → ℕ) := {x | ∀ k, S (nod x k) = true}

section Parts

variable {L : Type u} [Lattice L] [BoundedOrder L] [Nontrivial L] {X : Set (ℕ → ℕ)} (T : ell2 →L[ℂ] ell2)

/-- The topology and the gaps in part (a). -/
def PartA (e : Un L ↥X ≃o ↥(Lat T)) : Prop :=
  @IsClosedEmbedding ↥X ↥(Lat T) _ (strongLat T) (fun x => e (Un.br x)) ∧
    ∀ z z', z < z' → ¬ FiniteDimensional ℂ ↥((e z' : Submodule ℂ ell2) ⊓ (e z : Submodule ℂ ell2)ᗮ)

/-- Part (b). -/
def PartB : Prop :=
  ∀ B : ell2 →L[ℂ] ell2, B * T = T * B →
    (∃ q : ℕ → ℂ[X], ∀ x, Tendsto (fun n => aeval T (q n) x) atTop (𝓝 (B x))) ∧ ∀ M ∈ Lat T, ∀ x ∈ M, B x ∈ M

/-- The sequence `s` with the additional first entry `i`. -/
def cons (i : ℕ) (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => i
  | k + 1 => s k

/-- Part (c). -/
def PartC (e : Un L ↥X ≃o ↥(Lat T)) : Prop :=
  ∀ (s : ℕ → ℕ) (h : ∀ i : Fin 3, cons i s ∈ X),
    {B : ell2 →L[ℂ] ell2 | ∀ i : Fin 3, ∀ y ∈ (e (Un.br ⟨_, h i⟩) : Submodule ℂ ell2),
      B y ∈ (e (Un.br ⟨_, h i⟩) : Submodule ℂ ell2)} = polyWOT T ∧ algLat T = polyWOT T

end Parts

/-- A continuous map into the quasinilpotent contractions. -/
def IsQn {Y : Type} [TopologicalSpace Y] (T : Y → ell2 →L[ℂ] ell2) : Prop :=
  Continuous T ∧ ∀ y, ‖T y‖ ≤ 1 ∧ spectrum ℂ (T y) = {0}

/-- Part (a) for all sets of nodes. -/
def stmt_treeL_a : Prop :=
  ∀ (L : Type u) [Lattice L] [BoundedOrder L] [Nontrivial L] [Finite L],
    ∃ T : (ℕ → Bool) → ell2 →L[ℂ] ell2, IsQn T ∧ ∀ S, ∃ e : Un L ↥(Brs S) ≃o ↥(Lat (T S)), PartA (T S) e

/-- Parts (a) and (b) for all sets of nodes. -/
def stmt_treeL_ab : Prop :=
  ∀ (L : Type u) [Lattice L] [BoundedOrder L] [Nontrivial L] [Finite L],
    ∃ T : (ℕ → Bool) → ell2 →L[ℂ] ell2, IsQn T ∧
      ∀ S, PartB (T S) ∧ ∃ e : Un L ↥(Brs S) ≃o ↥(Lat (T S)), PartA (T S) e

/-- **The theorem** for all sets of nodes. -/
def stmt_treeL : Prop :=
  ∀ (L : Type u) [Lattice L] [BoundedOrder L] [Nontrivial L] [Finite L],
    ∃ T : (ℕ → Bool) → ell2 →L[ℂ] ell2, IsQn T ∧
      ∀ S, PartB (T S) ∧ ∃ e : Un L ↥(Brs S) ≃o ↥(Lat (T S)), PartA (T S) e ∧ PartC (T S) e

/-- The trees, with the topology of the product `{0, 1}^{ℕ^{<ω}}`: sets of finite sequences that contain
the empty sequence and all initial segments of their elements. -/
abbrev Tr : Type :=
  {τ : List ℕ → Bool // τ [] = true ∧ ∀ s t : List ℕ, s <+: t → τ t = true → τ s = true}

/-- The infinite branches of a tree. -/
def brT (τ : Tr) : Set (ℕ → ℕ) := {x | ∀ k, τ.1 (List.ofFn fun i : Fin k => x i) = true}

/-- Parts (a) and (b) for trees, as in the paper. -/
def stmt_treeL_paper_ab : Prop :=
  ∀ (L : Type u) [Lattice L] [BoundedOrder L] [Nontrivial L] [Finite L],
    ∃ T : Tr → ell2 →L[ℂ] ell2, IsQn T ∧ ∀ τ, PartB (T τ) ∧ ∃ e : Un L ↥(brT τ) ≃o ↥(Lat (T τ)), PartA (T τ) e

/-- **The theorem** for trees, as in the paper. -/
def stmt_treeL_paper : Prop :=
  ∀ (L : Type u) [Lattice L] [BoundedOrder L] [Nontrivial L] [Finite L],
    ∃ T : Tr → ell2 →L[ℂ] ell2, IsQn T ∧
      ∀ τ, PartB (T τ) ∧ ∃ e : Un L ↥(brT τ) ≃o ↥(Lat (T τ)), PartA (T τ) e ∧ PartC (T τ) e

end FinInv.TreeL
