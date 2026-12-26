import FinInv.TreeBranch
import FinInv.TreeDesc

/-!
# Operators with an invariant subspace do not form a Borel set

The statements on operators in `FinInv/SpecTree.lean`, which belong to T. S. Tomar, "Operators with invariant subspaces
do not form a Borel set", Theorem A and, for `stmt_tree`, Theorem E.

* `tree_operator : stmt_tree`: the map `S ↦ fT S` (`FinInv/TreeMap.lean`) is continuous for the operator norm. If `S`
  contains an infinite branch, then `fT S` has a nontrivial closed invariant subspace (`FinInv/TreeBranch.lean`), and
  otherwise it has none (`FinInv/TreeWait.lean`).
* `not_borel : stmt_borel`: the inverse image under this map of the set in question is the set of all `S` with an
  infinite branch, and this is not a Borel set (`FinInv/TreeDesc.lean`).
* `not_borel_coarser : stmt_borel_coarser`: every open set for a coarser topology is open for the
  norm topology.
* `hard : stmt_hard`: the composition with the map of `branch_hard` (`FinInv/TreeDesc.lean`).
-/

namespace FinInv.Tree

open ISP FinInv.CompLat MeasureTheory

theorem mem_hasInv (S : ℕ → Bool) : fT S ∈ HasInv ↔ Branch S := by
  constructor
  · intro h
    by_contra hS
    exact lat_of_not_branch S hS h
  · rintro ⟨z, h0, h1, h2⟩
    exact hasInv_of_branch ⟨h0, h1, h2⟩

/-- **The operator of a set of nodes.** -/
theorem tree_operator : stmt_tree :=
  ⟨fT, continuous_fT, fun S => ⟨norm_fT_le S, spectrum_fT S⟩, mem_hasInv⟩

/-- **Theorem A**, for the norm topology. -/
theorem not_borel : stmt_borel := by
  have key : ∀ N : Set (ell2 →L[ℂ] ell2), (∀ S, fT S ∈ N ↔ Branch S) →
      ¬ @MeasurableSet _ (borel (ell2 →L[ℂ] ell2)) N := fun N hN h => by
    have h1 : @Measurable _ _ (borel (ℕ → Bool)) (borel (ell2 →L[ℂ] ell2)) fT := continuous_fT.borel_measurable
    have h2 := h1 h
    rw [show fT ⁻¹' N = {S | Branch S} from Set.ext hN] at h2
    exact branch_not_borel h2
  exact ⟨key _ mem_hasInv, key _ fun S => ⟨fun h => (mem_hasInv S).1 h.1, fun h => ⟨(mem_hasInv S).2 h, spectrum_fT S⟩⟩⟩

/-- **Theorem A**, for all coarser topologies. -/
theorem not_borel_coarser : stmt_borel_coarser := by
  intro t ht
  exact ⟨fun h => not_borel.1 (borel_anti ht _ h), fun h => not_borel.2 (borel_anti ht _ h)⟩

/-- **Theorem A**: every analytic subset of the Baire space is reduced to `HasInv`. -/
theorem hard : stmt_hard := by
  intro A hA
  obtain ⟨g, hg, h⟩ := branch_hard A hA
  exact ⟨fun y => fT (g y), continuous_fT.comp hg, fun y => ⟨norm_fT_le _, spectrum_fT _⟩, fun y =>
    (h y).trans (mem_hasInv (g y)).symm⟩

end FinInv.Tree
