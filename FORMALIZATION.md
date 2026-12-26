# FORMALIZATION.md: Lean 4 formalization of Theorem A of "Operators with invariant subspaces do not form a Borel set"

This file is the inventory of a Lean 4 formalization of Theorem A of T. S. Tomar, "Operators with invariant subspaces do
not form a Borel set", version 1 (Zenodo 10.5281/zenodo.25645831). Numbers and letters refer to that version. The Lean
project is the folder `lean/`; paths below are relative to `lean/`. The files of this record are
`FinInv/SpecTree*.lean`, `FinInv/Tree*.lean` (namespace `FinInv.Tree`; `FinInv/TreeHyp.lean` and
`FinInv/TreeHypUp.lean`: `FinInv.Tree.Hyp`; `FinInv/TreeA.lean`: `FinInv.Tree.ThmA`; `FinInv/TreeComm.lean`:
`FinInv.Space.GenComm`) and `FinInv/GenRun.lean` (namespace `FinInv.Gen`); the other modules come from four other Lean
records (see the README).

## 1. Summary
- **Formalized** (no result has an unproved statement as a hypothesis): Theorem A, for closed invariant and for
  hyperinvariant subspaces, with and without the condition "quasinilpotent"; a part of Theorem E, for the lattice with
  two elements; and two classical facts on sets of finite sequences with an infinite branch.
- **Not formalized:** Corollary B, Theorems C, D and F, Proposition 1.1, the rest of Theorem E; see §4.
- **Axioms.** Every theorem depends at most on `propext`, `Classical.choice` and `Quot.sound`
  (`audit/AxiomsBorel.lean`). There is no `sorry`, no `axiom` and no `native_decide`.

## 2. Paper-to-Lean key
The statements are `def stmt_X : Prop` in `FinInv/SpecTreeA.lean`, `FinInv/SpecTree.lean`, `FinInv/SpecTreeUp.lean` and
`FinInv/SpecTreeHyp.lean`, in the namespace `FinInv.Tree`.

| Result | Lean statement | Lean theorem | File |
|---|---|---|---|
| **Theorem A**: the operators on `ℓ²` with a nontrivial closed invariant subspace, those with a nontrivial hyperinvariant subspace, and the quasinilpotent operators in these two sets form four complete analytic sets; none of them is a Borel set for the norm topology or for any coarser topology | `stmt_theoremA` | `FinInv.Tree.ThmA.theoremA` | `FinInv/TreeA.lean` |
| **A part of Theorem E**, for the lattice with two elements: a norm-continuous map `S ↦ T_S` into the quasinilpotent contractions such that `T_S` has a nontrivial closed invariant subspace, or a nontrivial hyperinvariant one, if and only if `S` contains an infinite branch; all closed invariant subspaces of `T_S` are hyperinvariant | `stmt_tree_hyp` | `FinInv.Tree.Hyp.tree_hyp` | `FinInv/TreeHyp.lean` |
| The same for closed invariant subspaces only | `stmt_tree` | `FinInv.Tree.tree_operator` | `FinInv/TreeMain.lean` |
| Closed invariant subspaces: not a Borel set for the norm topology | `stmt_borel` | `FinInv.Tree.not_borel` | `FinInv/TreeMain.lean` |
| Closed invariant subspaces: not a Borel set for any coarser topology | `stmt_borel_coarser` | `FinInv.Tree.not_borel_coarser` | `FinInv/TreeMain.lean` |
| Closed invariant subspaces: the reduction of the analytic subsets of `ℕ^ℕ` | `stmt_hard` | `FinInv.Tree.hard` | `FinInv/TreeMain.lean` |
| The weak operator topology is coarser than the strong one, and this one is coarser than the norm topology | `stmt_coarser` | `FinInv.Tree.coarser` | `FinInv/TreeUpper.lean` |
| Closed invariant subspaces: the set, its quasinilpotent part and the intersections with balls are analytic | `stmt_upper` | `FinInv.Tree.upper` | `FinInv/TreeUpper.lean` |
| Hyperinvariant subspaces: not a Borel set for the norm topology | `stmt_hyp_borel` | `FinInv.Tree.Hyp.hyp_not_borel` | `FinInv/TreeHyp.lean` |
| Hyperinvariant subspaces: not a Borel set for any coarser topology | `stmt_hyp_coarser` | `FinInv.Tree.Hyp.hyp_not_borel_coarser` | `FinInv/TreeHyp.lean` |
| Hyperinvariant subspaces: the reduction of the analytic subsets of `ℕ^ℕ` | `stmt_hyp_hard` | `FinInv.Tree.Hyp.hyp_hard` | `FinInv/TreeHyp.lean` |
| Hyperinvariant subspaces: the upper bound | `stmt_hyp_upper` | `FinInv.Tree.Hyp.hyp_upper` | `FinInv/TreeHypUp.lean` |
| The sets of finite sequences with an infinite branch do not form a Borel set (classical) | `stmt_branch` | `FinInv.Tree.branch_not_borel` | `FinInv/TreeDesc.lean` |
| Every analytic subset of `ℕ^ℕ` is reduced to the sets with an infinite branch (classical) | `stmt_branch_hard` | `FinInv.Tree.branch_hard` | `FinInv/TreeDesc.lean` |

The other steps of the proof:

| Step | Lean theorem or definition | File |
|---|---|---|
| Analytic sets and trees; the continuous reduction | `exists_code`, `branch_red`, `continuous_red` | `FinInv/TreeDesc.lean` |
| Copies of a finite-dimensional space that fill a part of `ℓ²` | `exists_emb_step`, `exists_emb_start` | `FinInv/TreeEmb.lean` |
| The limit space is `ℓ²` | `exists_level_zero`, `exists_row`, `exists_emt_of` | `FinInv/TreeTower.lean` |
| The labels and the maps; they depend on finitely many nodes at every time | `sys`, `phi_congr` | `FinInv/TreeSys.lean` |
| One choice of the construction for all sets of nodes | `exists_tstep`, `sts_congr` | `FinInv/TreeRun.lean` |
| The operator depends continuously on the set of nodes; quasinilpotent contractions | `norm_fT_sub_le`, `continuous_fT`, `norm_fT_le`, `spectrum_fT` | `FinInv/TreeMap.lean` |
| Copies of a level in a later level, for arbitrary finite lattices | `sp_jl`, `mean_near` | `FinInv/GenRun.lean` |
| If `w` is orthogonal to `q(T)v` for all polynomials `q`, there are late labels whose projections almost fix `v` and almost annihilate `w` | `exists_not_far`, `exists_cluster` | `FinInv/GenRun.lean` |
| The ancestors of a label | `cm_born`, `sum_cm`, `cm_wait` | `FinInv/TreeLaw.lean` |
| Waiting nodes give no invariant subspace; the case without an infinite branch | `wait_le`, `eq_zero_of_cluster`, `lat_of_not_branch` | `FinInv/TreeWait.lean` |
| The invariant subspace of an infinite branch | `cauchy_qb`, `hasInv_of_branch` | `FinInv/TreeBranch.lean` |
| Upper bound for closed invariant subspaces | `hasInv_iff`, `isClosed_col`, `image_inv3` | `FinInv/TreeUpper.lean` |
| Operators that commute with `T_S` are strong limits of polynomials in `T_S` | `exists_seq_poly`, `mem_polyWOT` | `FinInv/TreeComm.lean` |
| Every closed invariant subspace of `T_S` is hyperinvariant | `hyper_fT` | `FinInv/TreeHyp.lean` |
| Upper bound for hyperinvariant subspaces | `hasHyp_iff`, `weak_op`, `isClosed_gj`, `image_hyp4` | `FinInv/TreeHypUp.lean` |
| From `ℕ^ℕ` to all zero-dimensional Polish spaces; the weak operator topology | `exists_code_map`, `reduce`, `not_borel_wot` | `FinInv/TreeA.lean` |

## 3. Encoding notes
- `ell2` is `ℓ²(ℕ)` over `ℂ`. `HasInv` and `HasHyp` are the sets of the operators with a nontrivial closed invariant
  subspace and with a nontrivial hyperinvariant subspace, and `QN` is the set of the operators with spectrum `{0}`.
- `normTop`, `sot` and `wot` are the norm topology, the strong and the weak operator topology on the bounded operators,
  given as explicit topologies. In Mathlib `t₁ ≤ t` means that `t` is coarser than `t₁`. A Borel set for `t` is an
  element of `borel` for `t`, the σ-algebra generated by the open sets.
- `AnalyticSet` is the definition of Mathlib: empty or a continuous image of `ℕ → ℕ`. The paper calls a set of operators
  analytic if its intersections with all closed balls with center `0` are analytic; the Lean statement contains this and
  the statement for the whole set.
- "Zero-dimensional" is the condition that the sets that are open and closed form a basis of the topology. The space `Y`
  in `CompleteAnalytic` can lie in an arbitrary universe.
- The finite sequences of natural numbers are the natural numbers: `0` is the empty sequence, and the successors of the
  node `p` are `Nat.pair p i + 1`. A set of finite sequences is a function `ℕ → Bool`, and `Branch S` says that `S`
  contains an infinite branch.

## 4. Not formalized
- Corollary B, Theorem C, Proposition 1.1, Theorem D and Theorem F.
- Of Theorem E: the lattices with more than two elements, the isomorphism of `L ⊔ [τ]` onto `Lat T` and the
  homeomorphism, the infinite dimension of the gaps, and part (c) on reflexivity. That every operator that commutes with
  `T_S` is a strong limit of polynomials in `T_S` is a step of the proof (`exists_seq_poly`), not a statement of its
  own.
- The auxiliary statements of Sections 2 to 9 in exactly the form of the paper; the table in §2 names the steps of the
  formal proof.
- The remarks and questions.

## 5. Proof notes
- **Labels.** At the time `n` there are two labels for every natural number `t ≤ n`, whether or not the node `t` belongs
  to `S`; the labels of nodes that do not belong to `S`, or have a predecessor that does not, are mapped to `0`. So the
  finite lattices do not depend on `S`. In the paper there are labels only for the nodes of the given tree, and a node
  has one label when it is born; here both labels are mapped to one ancestor at this time. One node is born at every
  time, and in the paper one or three nodes; the sets of three nodes, and the passage from a tree `τ` to the tree `τ⁺`
  in Section 9 of the paper, are not needed for Theorem A.
- **One choice for all sets of nodes.** The step of the construction is an existence statement (`next4`, with part (c)
  for families of vectors). The states are chosen by recursion, depending only on the nodes `≤ n` in `S`.
- **The limit space.** The paper identifies the limit space with a space of functions. Here it is identified with `ℓ²`
  step by step: the copies of `E_n` fill the first rows of an orthonormal basis with two indices.
- **Waiting nodes.** The proof of `wait_le` is a dual form of that of the lemma on waiting nodes in the paper.
- **Exclusion.** The statements in `GenRun.lean` are those of the record of "Operators with a prescribed space of
  invariant subspaces", for arbitrary finite lattices.
- **Upper bounds.** The paper uses pairs of an operator and an orthogonal projection. Here `T` has a nontrivial closed
  invariant subspace if and only if there are vectors `v, w ≠ 0` with `⟨T^k v, w⟩ = 0` for all `k`, and a nontrivial
  hyperinvariant one if and only if there are `v, w ≠ 0` with `⟨B v, w⟩ = 0` for all `B` with `‖B‖ ≤ 1` that commute
  with `T`. For the second condition the operator is considered together with its adjoint; this corresponds to the
  strong* topology in the paper. A weak limit along an ultrafilter takes the place of the compactness of the unit ball.
- **All zero-dimensional Polish spaces.** Such a space has a continuous injective map into `ℕ^ℕ`, by the characteristic
  functions of a countable basis of sets that are open and closed. This reduces the statement to analytic subsets of
  `ℕ^ℕ`.

## 6. Checks and audits
- **Build:** the project is set up to build with `lake build` (default target `Borel`). The verification of this release
  compiled every module (the 214 modules of `FinInv/` and `ISP/` and the root `Borel.lean`) from source with `lean` in
  dependency order, into an empty build directory, with Lean 4 v4.35.0, the lakefile's options and Mathlib v4.35.0
  (pinned in `lean-toolchain` and `lake-manifest.json`); `lake` itself was not run in that verification.
- **Axioms:** `audit/AxiomsBorel.lean` (e.g. `lake env lean audit/AxiomsBorel.lean`) prints the axioms of 53 theorems,
  the 14 of the first table in §2 and 39 theorems about the steps of the proof, and checks, by `example`, that each of
  the first ones proves its statement.
- **Audits:** independent reviews compared the statements with the paper; each of the 20 files of this record was read
  in full by at least one reader. They found no error in a statement or a proof of this version, and their corrections
  to the documentation are applied. The modules of the other records were not read again in full; for them see the
  `FORMALIZATION.md`, §6, of those records.
