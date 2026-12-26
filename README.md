# Lean 4 formalization of Theorem A of "Operators with invariant subspaces do not form a Borel set"

**License:** Apache-2.0 (see `LICENSE`).

This folder contains a Lean 4 formalization of Theorem A of T. S. Tomar, "Operators with invariant subspaces do not form
a Borel set", version 1 (Zenodo 10.5281/zenodo.25645831; `main.tex` sha256
`0dea8654fd84cb95380c4e0c2423d3504a76560b6ca5b7ab149859f0926a7013`, `main.pdf` sha256
`000db2af9ce4f8ca8bbed7b0d37e0d5b58d6ffbd81537c8ba50ced88dfa01839`). Numbers and letters of results refer to that
version. The other theorems of the paper are not formalized, except for a part of Theorem E; see below.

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

**A part of Theorem E** is formalized, for the lattice with two elements: there is a map `S ↦ T_S`, continuous for the
operator norm, from the set of all sets `S` of finite sequences of natural numbers to the quasinilpotent contractions on
`ℓ²` such that the following statements are equivalent for every `S`: `T_S` has a nontrivial closed invariant subspace;
`T_S` has a nontrivial hyperinvariant subspace; `S` contains an infinite branch, that is, all finite initial segments of
an infinite sequence. Every closed invariant subspace of `T_S` is hyperinvariant (`FinInv.Tree.Hyp.tree_hyp`). Theorem E
is about trees; here `S` can be any set of finite sequences.

Also formalized are two facts that the paper quotes from descriptive set theory, for the sets `S` of finite sequences:
the sets with an infinite branch do not form a Borel set (`FinInv.Tree.branch_not_borel`), and every analytic subset of
`ℕ^ℕ` is the inverse image of the set of all `S` with an infinite branch under a continuous map
(`FinInv.Tree.branch_hard`).

**The proof** follows the paper: finite sets of labels for the nodes of a tree, two labels for every node that waits,
random maps between them, the step of "Compact lattices of invariant subspaces", and the comparison of the
finite-dimensional spaces for different trees. Details differ: there are labels for all nodes and not only for those in
the given set, the limit space is identified with `ℓ²` with finite sums only, and in the upper bounds pairs of vectors
take the place of orthogonal projections. See `FORMALIZATION.md`, §5.

None of these results has an unproved statement as a hypothesis. All theorems use at most the standard axioms `propext`,
`Classical.choice` and `Quot.sound`; there is no `sorry` and no `native_decide`. The inventory is
**`FORMALIZATION.md`**.

**Not formalized** are Corollary B, Theorem C (other Banach spaces), Proposition 1.1, Theorem D (finite lattices,
unicellular and reflexive operators), the rest of Theorem E (other finite lattices, the isomorphism of the lattice, the
homeomorphism, the infinite dimension of the gaps, the statement on limits of polynomials as a separate statement, and
reflexivity), Theorem F (computable operators), and the remarks and questions.

**Credits.** Theorem A is proved in the paper. That the contractions with a nontrivial closed invariant subspace form an
analytic set was noted before by S. Grivaux, É. Matheron and Q. Menet, as the paper says. Operators on `ℓ²` without
nontrivial closed invariant subspaces were first constructed by Claude (Anthropic), "A counterexample to the invariant
subspace problem on ℓ²" (Hexagon 2612.00240). The construction was developed further by H. Liu and Q. Guo and by W. Yuan
and Z. Ren (Hexagon 2612.04896). The step from one finite-dimensional space to the next one is that of T. S. Tomar,
"Compact lattices of invariant subspaces", version 3 (Zenodo 10.5281/zenodo.25581438), Proposition 4.6; the arrays, the
space `E'` and the method for the commutant that are used there are due to W. Yuan and Z. Ren, and the three steps that
exclude other invariant subspaces go back to Claude (Anthropic) and to H. Liu and Q. Guo. That the trees with an
infinite branch form a complete analytic set is a classical theorem. The manuscripts and preprints named here, including
those of the author, have not been refereed. For `ℓ²` and some of the earlier results there are Lean 4 formalizations by
others; they are named in the README of the fourth Lean record cited below. We have not built these files, and nothing
in this record uses them. Parts of the project `isp-hilbert-spaces` in `github.com/anthropics/formal-math` were read as
text for that record; no text or code was copied from it.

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
The files of this record that do not come from other records are the 20 files `lean/FinInv/SpecTree*.lean`,
`lean/FinInv/Tree*.lean` and `lean/FinInv/GenRun.lean`:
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

The other files are:
- the modules from other records, see above;
- `lean/Borel.lean`: the root module, which imports the 20 files;
- `lean/audit/AxiomsBorel.lean`: the axioms of 53 theorems, and checks that the 14 main ones prove their statements.

## Build and verify
- Toolchain: Lean 4 v4.35.0 and Mathlib v4.35.0 (`lean/lean-toolchain`, `lean/lake-manifest.json`).
- Build: `cd lean && lake exe cache get && lake build`.
- Verify: `lake env lean audit/AxiomsBorel.lean` (prints the axioms of each theorem).
- How this release was checked: every module (the 214 modules of `lean/FinInv/` and `lean/ISP/` and the root
  `lean/Borel.lean`) was compiled from source with `lean` in dependency order (same toolchain, options and pinned
  Mathlib), and `audit/AxiomsBorel.lean` was run; `lake` itself was not run in that check.
- Checksums: `sha256sum -c SHA256SUMS`.
