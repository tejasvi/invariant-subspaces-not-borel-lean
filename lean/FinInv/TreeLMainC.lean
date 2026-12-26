import FinInv.TreeLMain
import FinInv.TreeLRefl

/-!
# Operators whose invariant subspaces are a finite lattice and the branches of a tree: all parts

The statements `stmt_treeL` and `stmt_treeL_paper` of `FinInv/SpecTreeL.lean`, which belong to T. S. Tomar, "Operators
with invariant subspaces do not form a Borel set", section "Trees", Theorem E. Parts (a) and (b) are proved in
`FinInv/TreeLMain.lean` and part (c) in `FinInv/TreeLRefl.lean`.

* `treeL`: the theorem for all sets of nodes. `treeL_paper`: the theorem for trees, as in the paper.
-/

namespace FinInv.TreeL

open ISP FinInv.CompLat

universe u v

theorem PartC.congr {L : Type u} [Lattice L] [BoundedOrder L] [Nontrivial L] {L' : Type v} [Lattice L']
    [BoundedOrder L'] [Nontrivial L'] (f : L ≃o L') {X : Set (ℕ → ℕ)} {T : ell2 →L[ℂ] ell2} {e : Un L' ↥X ≃o ↥(Lat T)}
    (h : PartC T e) : PartC T ((Un.congr f ↥X).trans e) := fun s hs => h s hs

/-- **The theorem** for all sets of nodes. -/
theorem treeL : stmt_treeL.{u} := by
  intro L _ _ _ _
  obtain ⟨L', _, _, _, _, ⟨f⟩⟩ := exists_small L
  have _ : Fintype L' := Fintype.ofFinite L'
  exact ⟨fL L', isQn_fL L', fun S => ⟨partB L' S, (Un.congr f ↥(Brs S)).trans isoZ, (partA S).congr f,
    (partC S (partB L' S)).congr f⟩⟩

/-- **The theorem** for trees, as in the paper. -/
theorem treeL_paper : stmt_treeL_paper.{u} := by
  intro L _ _ _ _
  obtain ⟨T, hT, h⟩ := treeL L
  refine ⟨fun τ => T (num τ), ⟨hT.1.comp continuous_num, fun τ => hT.2 _⟩, fun τ => ⟨(h (num τ)).1, ?_⟩⟩
  have h1 := (h (num τ)).2
  rwa [Brs_num] at h1

end FinInv.TreeL
