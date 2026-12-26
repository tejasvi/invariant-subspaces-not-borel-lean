# FORMALIZATION.md: Lean 4 formalization of Theorems A and E and Corollary B of "Operators with invariant subspaces do not form a Borel set"

This file is the inventory of a Lean 4 formalization of Theorems A and E and Corollary B of T. S. Tomar, "Operators with
invariant subspaces do not form a Borel set", version 1 (Zenodo 10.5281/zenodo.25645831). Numbers and letters refer to
that version. The Lean project is the folder `lean/`; paths below are relative to `lean/`. The files of this record are
`FinInv/SpecTree*.lean`, `FinInv/Tree*.lean` (namespace `FinInv.Tree`; `FinInv/TreeHyp.lean` and
`FinInv/TreeHypUp.lean`: `FinInv.Tree.Hyp`; `FinInv/TreeA.lean`: `FinInv.Tree.ThmA`; `FinInv/TreeB.lean`:
`FinInv.Tree.CorB`; `FinInv/SpecTreeL.lean` and `FinInv/TreeL*.lean`: `FinInv.TreeL`; `FinInv/TreeComm.lean`:
`FinInv.Space.GenComm`) and `FinInv/Gen*.lean` (`FinInv/GenLComm.lean`: `FinInv.TreeL.Comm`; `FinInv/GenLHgt.lean`:
`FinInv.GenL`; `FinInv/GenLMeet.lean`: `FinInv.TreeL`; `FinInv/GenLStep.lean`: `FinInv.TreeL`; `FinInv/GenLThr.lean`:
`FinInv.TreeL`; `FinInv/GenPush.lean`: `FinInv.FinHt`; `FinInv/GenRun.lean`: `FinInv.Gen`; `FinInv/GenThread.lean`:
`FinInv.FinHt`); the other modules come from four other Lean records (see the README).

## 1. Summary
- **Formalized** (no result has an unproved statement as a hypothesis): Theorem A, for closed invariant and for
  hyperinvariant subspaces, with and without the condition "quasinilpotent"; Corollary B; Theorem E, for every finite
  lattice with at least two elements; and two classical facts on sets of finite sequences with an infinite branch.
  Corollary B and Theorem E are new in version 2, except for a part of Theorem E for the lattice with two elements.
- **Not formalized:** Proposition 1.1 and Theorems C, D and F; see §4.
- **Axioms.** Every theorem depends at most on `propext`, `Classical.choice` and `Quot.sound`
  (`audit/AxiomsBorel.lean`). There is no `sorry`, no `axiom` and no `native_decide`.

## 2. Paper-to-Lean key
The statements are `def stmt_X : Prop` in `FinInv/SpecTreeA.lean`, `FinInv/SpecTree.lean`, `FinInv/SpecTreeUp.lean`,
`FinInv/SpecTreeHyp.lean` and `FinInv/SpecTreeB.lean`, in the namespace `FinInv.Tree`, and in `FinInv/SpecTreeL.lean`,
in the namespace `FinInv.TreeL`.

| Result | Lean statement | Lean theorem | File |
|---|---|---|---|
| **Theorem A**: the operators on `ℓ²` with a nontrivial closed invariant subspace, those with a nontrivial hyperinvariant subspace, and the quasinilpotent operators in these two sets form four complete analytic sets; none of them is a Borel set for the norm topology or for any coarser topology | `stmt_theoremA` | `FinInv.Tree.ThmA.theoremA` | `FinInv/TreeA.lean` |
| **Corollary B (a)**: no Borel map assigns to every operator with a nontrivial closed invariant subspace such a subspace, for the norm topology and all coarser topologies on the operators | `stmt_corB_a` | `FinInv.Tree.CorB.corB_a` | `FinInv/TreeB.lean` |
| **Corollary B (b)**: countably many coanalytic or norm-Borel sets of operators with a nontrivial closed invariant subspace do not contain all quasinilpotent ones | `stmt_corB_b` | `FinInv.Tree.CorB.corB_b` | `FinInv/TreeB.lean` |
| **Corollary B (c)**: for every analytic set of operators without nontrivial closed invariant subspaces there is a quasinilpotent one that is not similar to any element of the set | `stmt_corB_c` | `FinInv.Tree.CorB.corB_c` | `FinInv/TreeB.lean` |
| **Theorem E**, for every finite lattice `L` with at least two elements and for trees: (a) the isomorphism of `L ⊔ [τ]` onto `Lat T_τ`, the homeomorphism of `[τ]` onto a closed subset, the infinite dimension of the gaps; (b) the operators that commute with `T_τ`; (c) three subspaces that determine the algebra, reflexivity; `τ ↦ T_τ` is norm-continuous, with quasinilpotent contractions as values | `stmt_treeL_paper` | `FinInv.TreeL.treeL_paper` | `FinInv/TreeLMainC.lean` |
| Theorem E for all sets of finite sequences in place of trees | `stmt_treeL` | `FinInv.TreeL.treeL` | `FinInv/TreeLMainC.lean` |
| Theorem E (a), (b) for trees | `stmt_treeL_paper_ab` | `FinInv.TreeL.treeL_paper_ab` | `FinInv/TreeLMain.lean` |
| Theorem E (a), (b) for all sets of finite sequences | `stmt_treeL_ab` | `FinInv.TreeL.treeL_ab` | `FinInv/TreeLMain.lean` |
| Theorem E (a) for all sets of finite sequences | `stmt_treeL_a` | `FinInv.TreeL.treeL_a` | `FinInv/TreeLMain.lean` |
| A part of Theorem E with a shorter proof, for the lattice with two elements: a norm-continuous map `S ↦ T_S` into the quasinilpotent contractions such that `T_S` has a nontrivial closed invariant subspace, or a nontrivial hyperinvariant one, if and only if `S` contains an infinite branch; all closed invariant subspaces of `T_S` are hyperinvariant | `stmt_tree_hyp` | `FinInv.Tree.Hyp.tree_hyp` | `FinInv/TreeHyp.lean` |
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

Further steps of the proof of Corollary B and of Theorem E for all finite lattices:

| Step | Lean theorem or definition | File |
|---|---|---|
| The sets of finite sequences without an infinite branch do not form an analytic set | `not_analytic` | `FinInv/TreeB.lean` |
| No Borel choice; similar operators | `no_choice`, `hasInv_of_similar`, `analytic_sim` | `FinInv/TreeB.lean` |
| The lattice `L ⊔ V`; the condition on the step for (c) | `forcing_tri` | `FinInv/TreeLUn.lean` |
| Birth times: the sequences `(0)⌢s`, `(1)⌢s`, `(2)⌢s` are born together | `bt_twin` | `FinInv/TreeLSys.lean` |
| The operator for all sets of nodes: continuity, contractions, spectrum | `fL`, `isQn_fL` | `FinInv/TreeLMap.lean` |
| Intersections at even and sums at odd levels | `split_le` | `FinInv/GenLMeet.lean` |
| The gaps have infinite dimension | `infinite_dim_ST` | `FinInv/GenLThr.lean` |
| The order of the subspaces | `Hz_le_iff` | `FinInv/TreeLOrd.lean` |
| A compatible sequence of nodes stops at one node or follows a branch; waiting nodes; there are no other subspaces | `node_seq`, `both_zero`, `exists_prj` | `FinInv/TreeLClus.lean` |
| The homeomorphism onto a closed subset | `closedEmbedding` | `FinInv/TreeLTop.lean` |
| Operators that commute with `T_S` are strong limits of polynomials | `exists_seq` | `FinInv/GenLComm.lean` |
| Part (b) | `partB` | `FinInv/TreeLMain.lean` |
| Part (c) | `near_level`, `form_le`, `comm_of_near`, `commutes`, `partC` | `FinInv/TreeLRefl.lean` |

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
- In `stmt_corB_a` the Borel sets of the set of the operators with a nontrivial closed invariant subspace are the traces
  of the Borel sets of all operators, and a map into the projections is a map into the operators whose values are
  orthogonal projections. A set is coanalytic if the intersections of its complement with all balls are analytic
  (`IsCoAn`).
- `Un L V` is the disjoint union `L ⊔ V` with its order. In `stmt_treeL_paper` a tree is a set of elements of `List ℕ`
  that contains the empty list and all initial segments of its elements, and the set of all trees has the topology of
  the product `{0, 1}^{List ℕ}`. In `stmt_treeL` a set of finite sequences is a function `ℕ → Bool`, as in the last item
  of this list; if `S` is not a tree, only the sequences count whose finite initial segments all belong to `S`.
- "The limit of a sequence of polynomials" in (b) is a sequence `q_n` with `q_n(T) x → B x` for all `x`. `polyWOT T` is
  the closure of the polynomials in `T` in the weak operator topology, and `algLat T` is the set of all operators that
  leave all closed invariant subspaces of `T` invariant.
- In all other statements the finite sequences of natural numbers are the natural numbers: `0` is the empty sequence,
  and the successors of the node `p` are `Nat.pair p i + 1`. A set of finite sequences is a function `ℕ → Bool`, and
  `Branch S` says that `S` contains an infinite branch.

## 4. Not formalized
- Proposition 1.1 and Theorems C, D and F.
- The auxiliary statements of Sections 2 to 9 in exactly the form of the paper; the table in §2 names the steps of the
  formal proof.
- The remarks and questions.

## 5. Proof notes
- **Labels** (for the lattice with two elements; for all finite lattices see below). At the time `n` there are two
  labels for every natural number `t ≤ n`, whether or not the node `t` belongs to `S`; the labels of nodes that do not
  belong to `S`, or have a predecessor that does not, are mapped to `0`. So the finite lattices do not depend on `S`. In
  the paper there are labels only for the nodes of the given tree, and a node has one label when it is born; here both
  labels are mapped to one ancestor at this time. One node is born at every time, and in the paper one or three nodes;
  the sets of three nodes, and the passage from a tree `τ` to the tree `τ⁺` in Section 9 of the paper, are not needed
  for Theorem A.
- **One choice for all sets of nodes.** The step of the construction is an existence statement (`next4`, with part (c)
  for families of vectors). The states are chosen by recursion, depending only on the nodes `≤ n` in `S`.
- **The limit space.** The paper identifies the limit space with a space of functions. Here it is identified with `ℓ²`
  step by step: the copies of `E_n` fill the first rows of an orthonormal basis with two indices.
- **Waiting nodes.** The proof of `wait_le` is a dual form of that of the lemma on waiting nodes in the paper.
- **Exclusion.** The statements in `GenRun.lean` are those of the record of "Operators with a prescribed space of
  invariant subspaces", for arbitrary finite lattices.
- **Corollary B.** The three parts are proved on the set of all sets of finite sequences, by the map `S ↦ T_S` for the
  lattice with two elements. For (a) the paper extends the map from `𝒩` to all operators by a theorem of Kuratowski;
  here the vectors `f(T_S) e_j` are extended to all `S`.
- **Theorem E for all finite lattices.** The finite lattice at the time `n` is `L ⊔ V_n`, and the maps are the identity
  on `L`. As above, `V_n` consists of two labels for every node that is born up to the time `n`, whether or not it
  belongs to `S`. Branches and elements of `L` are treated in the same way, as compatible sets of labels. If one of two
  incomparable elements is a branch, one lemma (`split_le`) gives the intersections, at even times, and the sums, at odd
  times; for two elements of `L` see `Ht_inf` and `Pt_sup` in `FinInv/GenThread.lean`. The sequences `(0)⌢s`, `(1)⌢s`
  and `(2)⌢s` are born at the same time, as in the paper. In (c) the estimate for an operator that leaves the three
  subspaces invariant is linear in `λ_n`.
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
  compiled every module (the 236 modules of `FinInv/` and `ISP/` and the root `Borel.lean`) from source with `lean` in
  dependency order, into an empty build directory, with Lean 4 v4.35.0, the lakefile's options and Mathlib v4.35.0
  (pinned in `lean-toolchain` and `lake-manifest.json`); `lake` itself was not run in that verification.
- **Axioms:** `audit/AxiomsBorel.lean` (e.g. `lake env lean audit/AxiomsBorel.lean`) prints the axioms of 82 theorems,
  the 22 of the first table in §2 and 60 theorems about the steps of the proof, and checks, by `example`, that each of
  the first ones proves its statement.
- **Audits:** independent reviews compared the statements with the paper; each of the 42 files of this record was read
  in full by at least one reader. They found no error in a statement or a proof of this version, and their corrections
  to the documentation are applied. The modules of the other records were not read again in full; for them see the
  `FORMALIZATION.md`, §6, of those records.
