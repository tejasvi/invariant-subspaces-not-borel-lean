# Lean 4 formalization of Theorems A and E and Corollary B of "Operators with invariant subspaces do not form a Borel set"

**Changes.** Version 2 adds Corollary B and the whole of Theorem E, in 22 new files; version 1 contained Theorem A and a
part of Theorem E for the lattice with two elements. The other Lean modules are those of version 1, unchanged, except
the root module, the file with the axiom checks and comments in `SpecTree.lean`, `GenRun.lean` and `TreeComm.lean`.

**License:** Apache-2.0 (see `LICENSE`).

This folder contains a Lean 4 formalization of Theorems A and E and Corollary B of T. S. Tomar, "Operators with
invariant subspaces do not form a Borel set", version 1 (Zenodo 10.5281/zenodo.25645831; `main.tex` sha256
`0dea8654fd84cb95380c4e0c2423d3504a76560b6ca5b7ab149859f0926a7013`, `main.pdf` sha256
`000db2af9ce4f8ca8bbed7b0d37e0d5b58d6ffbd81537c8ba50ced88dfa01839`). Numbers and letters of results refer to that
version. The other theorems of the paper are not formalized; see below.

Let `𝓑(ℓ²)` be the set of all bounded operators on `ℓ²`. A closed subspace of `ℓ²` is *nontrivial* if it is different
from `0` and `ℓ²`. It is *hyperinvariant* for an operator `T` if it is invariant under all bounded operators that
commute with `T`. A subset of a Polish space is *analytic* if it is empty or a continuous image of the space `ℕ^ℕ`. The
closed balls in `𝓑(ℓ²)` with center `0` are Polish spaces for the strong operator topology, and a set `X ⊆ 𝓑(ℓ²)` is
called analytic if its intersections with all these balls are analytic. It is *complete analytic* if it is analytic and
if for every analytic subset `A` of a zero-dimensional Polish space `Y` there is a map `g : Y → 𝓑(ℓ²)`, continuous for
the operator norm and with bounded range, such that `A = {y ∈ Y : g(y) ∈ X}`.

**Theorem A** is formalized as it is stated in the paper (`FinInv.Tree.ThmA.theoremA`): the set of all operators on `ℓ²`
that have a nontrivial closed invariant subspace is complete analytic. The same is true for the set of all operators
that have a nontrivial hyperinvariant subspace, and for the intersections of these two sets with the set of all
quasinilpotent operators. None of these four sets is a Borel set, and none of them is a Borel set for the norm topology.
In Lean the last statement is made for the norm topology and for every topology that is coarser than the norm topology;
this contains the strong and the weak operator topology (`FinInv.Tree.coarser`). The sets and their intersections with
all balls are analytic for the strong operator topology.

**Corollary B** is formalized. Let `𝒩` be the set of all operators on `ℓ²` that have a nontrivial closed invariant
subspace. (a) There is no Borel map `f` from `𝒩` to the set of all orthogonal projections, with the strong operator
topology, such that the range of `f(T)` is a nontrivial closed invariant subspace of `T` for every `T ∈ 𝒩`
(`FinInv.Tree.CorB.corB_a`). In the paper the Borel structure of `𝒩` is that of the weak operator topology; in Lean the
statement is made for the norm topology and all coarser topologies. (b) Let `𝒩_1, 𝒩_2, …` be coanalytic subsets of `𝒩`,
or Borel subsets for the norm topology. There is a quasinilpotent operator in `𝒩` that does not belong to any of the
sets `𝒩_k` (`FinInv.Tree.CorB.corB_b`). (c) Let `𝒳` be an analytic set of operators without nontrivial closed invariant
subspaces. There is a quasinilpotent operator without nontrivial closed invariant subspaces that is not similar to any
element of `𝒳` (`FinInv.Tree.CorB.corB_c`).

**Theorem E** is formalized as it is stated in the paper (`FinInv.TreeL.treeL_paper`). For a tree `τ` of finite
sequences of natural numbers let `[τ]` be the set of its infinite branches, and for a finite lattice `L` with at least
two elements let `L ⊔ [τ]` be the disjoint union, where every branch is between the least and the greatest element of
`L` and is not comparable with any other element. There is a map `τ ↦ T_τ` from the set of all trees to the set of all
quasinilpotent contractions on `ℓ²`, continuous for the operator norm, such that the following holds for every `τ` and
`T = T_τ`:
- (a) there is an isomorphism `z ↦ ℋ_z` of the lattice `L ⊔ [τ]` onto the lattice `Lat T` of the closed invariant
  subspaces of `T`; the map `x ↦ ℋ_x` is a homeomorphism of `[τ]` onto a closed subset of `Lat T`, for the strong
  operator topology of the orthogonal projections; if `z < z'`, then `ℋ_{z'} ⊖ ℋ_z` has infinite dimension;
- (b) every bounded operator that commutes with `T` is the limit of a sequence of polynomials in `T` for the strong
  operator topology, and every closed invariant subspace of `T` is hyperinvariant;
- (c) let `s` be an infinite sequence of natural numbers; if the three sequences `x_i = (i)⌢s`, `i = 0, 1, 2`, belong to
  `[τ]`, then the algebra of all bounded operators that leave `ℋ_{x_0}`, `ℋ_{x_1}` and `ℋ_{x_2}` invariant is the
  closure of the set of all polynomials in `T` in the weak operator topology, and `T` is reflexive, that is, this
  closure is also the algebra of all bounded operators that leave all closed invariant subspaces of `T` invariant.

The Lean record also contains the theorem for all sets `S` of finite sequences in place of trees, where `[S]` is the set
of the infinite sequences whose finite initial segments all belong to `S` (`FinInv.TreeL.treeL`), and the shorter proof
for the lattice with two elements that is used for Theorem A: `T_S` has a nontrivial closed invariant subspace, or a
nontrivial hyperinvariant one, if and only if all finite initial segments of some infinite sequence belong to `S`
(`FinInv.Tree.Hyp.tree_hyp`).

Also formalized are two facts that the paper quotes from descriptive set theory, for the sets `S` of finite sequences:
the sets with an infinite branch do not form a Borel set (`FinInv.Tree.branch_not_borel`), and every analytic subset of
`ℕ^ℕ` is the inverse image of the set of all `S` with an infinite branch under a continuous map
(`FinInv.Tree.branch_hard`).

**The proof** follows the paper: finite sets of labels for the nodes of a tree, two labels for every node that waits,
random maps between them, the step of "Compact lattices of invariant subspaces", and the comparison of the
finite-dimensional spaces for different trees. Theorem A and Corollary B are proved with the lattice with two elements
and without the topology of the set of branches. Details differ: there are labels for all nodes and not only for those
in the given set, the limit space is identified with `ℓ²` with finite sums only, and in the upper bounds pairs of
vectors take the place of orthogonal projections. See `FORMALIZATION.md`, §5.

None of these results has an unproved statement as a hypothesis. All theorems use at most the standard axioms `propext`,
`Classical.choice` and `Quot.sound`; there is no `sorry` and no `native_decide`. The inventory is
**`FORMALIZATION.md`**.

**Not formalized** are Proposition 1.1, Theorem C (other Banach spaces), Theorem D (the sets of all operators whose
lattice is a given finite lattice, unicellular and reflexive operators), Theorem F (computable operators), and the
remarks and questions.

**Credits.** Theorems A and E and Corollary B are proved in the paper. That the contractions with a nontrivial closed
invariant subspace form an analytic set was noted before by S. Grivaux, É. Matheron and Q. Menet, as the paper says.
Operators on `ℓ²` without nontrivial closed invariant subspaces were first constructed by Claude (Anthropic), "A
counterexample to the invariant subspace problem on ℓ²" (Hexagon 2612.00240). The construction was developed further by
H. Liu and Q. Guo and by W. Yuan and Z. Ren (Hexagon 2612.04896). The step from one finite-dimensional space to the next
one is that of T. S. Tomar, "Compact lattices of invariant subspaces", version 3 (Zenodo 10.5281/zenodo.25581438),
Proposition 4.6; the arrays, the space `E'` and the method for the commutant that are used there are due to W. Yuan and
Z. Ren, and the three steps that exclude other invariant subspaces go back to Claude (Anthropic) and to H. Liu and Q.
Guo. That every finite lattice with at least two elements is the lattice of the closed invariant subspaces of an
operator on `ℓ²` was proved by H. Liu and Q. Guo. The method for (c) of Theorem E, including the condition on the step,
is due to W. Yuan and Z. Ren, who proved for certain operators with a compact zero-dimensional space of nontrivial
closed invariant subspaces that any three of these subspaces determine the algebra (Hexagon 2612.04896, Theorem 8); the
step that is used for it rests on Proposition 3.4 of "Compact lattices of invariant subspaces". For a fixed tree and the
lattice with two elements part (a) of Theorem E is a special case of the main theorem of T. S. Tomar, "Operators with a
prescribed space of invariant subspaces"; the paper adds that the operator depends continuously on the tree. That the
trees with an infinite branch form a complete analytic set is a classical theorem. The manuscripts and preprints named
here, including those of the author, have not been refereed. For `ℓ²` and some of the earlier results there are Lean 4
formalizations by others; they are named in the README of the fourth Lean record cited below. We have not built these
files, and nothing in this record uses them. Parts of the project `isp-hilbert-spaces` in
`github.com/anthropics/formal-math` were read as text for that record; no text or code was copied from it.

**Modules from other records.** The proof uses 13 modules `lean/FinInv/SpecSpace*.lean` and `lean/FinInv/Space*.lean` of
version 2 of the Lean record of "Operators with a prescribed space of invariant subspaces" (Zenodo
10.5281/zenodo.25655585), 57 modules `lean/FinInv/SpecCompLat*.lean` and `lean/FinInv/CompLat*.lean` of version 2 of the
Lean record of "Compact lattices of invariant subspaces" (Zenodo 10.5281/zenodo.25645825), 25 modules
`lean/FinInv/SpecContLat*.lean` and `lean/FinInv/ContLat*.lean` of version 3 of the Lean record of "Continuous lattices
of invariant subspaces" (Zenodo 10.5281/zenodo.25611723), and 48 other modules in `lean/FinInv/` and 51 modules in
`lean/ISP/` of version 6 of the Lean record of "Operators with finitely many invariant subspaces" (Zenodo
10.5281/zenodo.25601721). They are included unchanged. Their comments also mention results and files that are not part
of the present record; for these see those records.

## Layout
The files of this record that do not come from other records are the 42 files `lean/FinInv/SpecTree*.lean`,
`lean/FinInv/Tree*.lean` and `lean/FinInv/Gen*.lean`:
- `SpecTreeA.lean`: the statement of Theorem A (no proofs). `TreeA.lean`: its proof from the following files.
- `SpecTree.lean`, `SpecTreeUp.lean`, `SpecTreeHyp.lean`: the definitions, and the statements for the closed invariant
  subspaces, the upper bounds, and the hyperinvariant subspaces (no proofs).
- `TreeDesc.lean`: the sets of finite sequences with an infinite branch.
- `TreeEmb.lean`, `TreeTower.lean`: the identification of the limit space with `ℓ²`. `TreeSys.lean`, `TreeRun.lean`,
  `TreeMap.lean`: the labels and maps, the choice of the construction for all sets of nodes, and the continuity of
  `S ↦ T_S`.
- `GenRun.lean`: copies and the exclusion of other invariant subspaces, for arbitrary finite lattices. `TreeLaw.lean`:
  the ancestors of a label.
- `TreeWait.lean`: without an infinite branch there is no nontrivial closed invariant subspace. `TreeBranch.lean`: an
  infinite branch gives one. `TreeMain.lean`: the statements of `SpecTree.lean` on operators.
- `TreeUpper.lean`: the upper bound for closed invariant subspaces.
- `TreeComm.lean`: the operators that commute with `T_S`. `TreeHyp.lean`, `TreeHypUp.lean`: the statements on
  hyperinvariant subspaces.

New in version 2 are the following 22 of them:
- `SpecTreeB.lean`: the statement of Corollary B (no proofs). `TreeB.lean`: its proof.
- `SpecTreeL.lean`: the statement of Theorem E (no proofs, except that the order on `L ⊔ [τ]` is an order).
- `TreeLUn.lean`: the lattice `L ⊔ V`. `TreeLSys.lean`: birth times, labels and maps. `GenLStep.lean`: one step of the
  construction. `TreeLRun.lean`, `TreeLMap.lean`: one choice of the construction for all sets of nodes, and the
  continuity of `S ↦ T_S`.
- `GenPush.lean`, `GenThread.lean`, `GenLThr.lean`, `GenLMeet.lean`: the subspaces that belong to compatible labels,
  their intersections and sums, for arbitrary finite lattices. `GenLHgt.lean`: lattices with a bound for the length of
  chains.
- `TreeLLaw.lean`: the ancestors of a label. `TreeLBr.lean`, `TreeLOrd.lean`: the subspaces of the branches and of the
  elements of `L`, and their order. `TreeLClus.lean`, `TreeLTop.lean`: there are no other closed invariant subspaces,
  and the topology of the set of branches.
- `GenLComm.lean`: the operators that commute with `T_S`. `TreeLRefl.lean`: part (c). `TreeLMain.lean`,
  `TreeLMainC.lean`: Theorem E.

The other files are:
- the modules from other records, see above;
- `lean/Borel.lean`: the root module, which imports the 42 files;
- `lean/audit/AxiomsBorel.lean`: the axioms of 82 theorems, and checks that the 22 main ones prove their statements.

## Build and verify
- Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`lean/lean-toolchain`, `lean/lake-manifest.json`).
- Build: `cd lean && lake exe cache get && lake build`.
- Verify: `lake env lean audit/AxiomsBorel.lean` (prints the axioms of each theorem).
- How this release was checked: every module (the 236 modules of `lean/FinInv/` and `lean/ISP/` and the root
  `lean/Borel.lean`) was compiled from source with `lean` in dependency order (same toolchain, options and pinned
  Mathlib), and `audit/AxiomsBorel.lean` was run; `lake` itself was not run in that check.
- Checksums: `sha256sum -c SHA256SUMS`.
