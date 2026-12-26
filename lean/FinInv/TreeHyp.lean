import FinInv.SpecTreeHyp
import FinInv.TreeComm
import FinInv.TreeMain
import FinInv.CompLatRefl

/-!
# Operators with a hyperinvariant subspace do not form a Borel set

The statements `stmt_tree_hyp`, `stmt_hyp_borel`, `stmt_hyp_coarser` and `stmt_hyp_hard` of `FinInv/SpecTreeHyp.lean`,
which belong to T. S. Tomar, "Operators with invariant subspaces do not form a Borel set", Theorem A and, for
`stmt_tree_hyp`, Theorem E.

* `hasHyp_subset`: a hyperinvariant subspace of `T` is invariant under `T`.
* `hyper_fT`: for the operators `fT S` of `FinInv/TreeMap.lean` every closed invariant subspace is hyperinvariant. An
  operator that commutes with `fT S` belongs to `𝒲(fT S)` (`mem_polyWOT` in `FinInv/TreeComm.lean`), and the operators
  in `𝒲(T)` leave all closed invariant subspaces of `T` invariant (`polyWOT_subset`).
* `mem_hasHyp`: so `fT S` has a nontrivial hyperinvariant subspace if and only if `S` contains an infinite branch.
* `tree_hyp`, `hyp_not_borel`, `hyp_not_borel_coarser`, `hyp_hard`: the statements, as in `FinInv/TreeMain.lean`.
-/

namespace FinInv.Tree.Hyp

open ISP FinInv.CompLat MeasureTheory

/-- A hyperinvariant subspace is invariant. -/
theorem hasHyp_subset : HasHyp ⊆ HasInv := by
  rintro T ⟨M, h0, h1, h2, h3⟩
  exact ⟨M, ⟨h0, h3 T rfl⟩, h1, h2⟩

/-- **Every closed invariant subspace of `fT S` is hyperinvariant.** -/
theorem hyper_fT (S : ℕ → Bool) {M : Submodule ℂ ell2} (hM : M ∈ Lat (fT S)) {B : ell2 →L[ℂ] ell2}
    (hB : B * fT S = fT S * B) : ∀ x ∈ M, B x ∈ M := by
  have h1 : B ∈ polyWOT (fT S) := FinInv.Space.GenComm.mem_polyWOT (R := trun S) (emt S) hB
  exact polyWOT_subset ell2 (fT S) h1 M hM

theorem mem_hasHyp (S : ℕ → Bool) : fT S ∈ HasHyp ↔ Branch S := by
  rw [← mem_hasInv]
  refine ⟨fun h => hasHyp_subset h, ?_⟩
  rintro ⟨M, hM, h1, h2⟩
  exact ⟨M, hM.1, h1, h2, fun B hB => hyper_fT S hM hB⟩

/-- **The operator of a set of nodes**, with hyperinvariant subspaces. -/
theorem tree_hyp : stmt_tree_hyp :=
  ⟨fT, continuous_fT, fun S => ⟨norm_fT_le S, spectrum_fT S⟩, fun S =>
    ⟨mem_hasInv S, mem_hasHyp S, fun _ hM _ hB => hyper_fT S hM hB⟩⟩

/-- **Theorem A** for hyperinvariant subspaces, for the norm topology. -/
theorem hyp_not_borel : stmt_hyp_borel := by
  have key : ∀ N : Set (ell2 →L[ℂ] ell2), (∀ S, fT S ∈ N ↔ Branch S) →
      ¬ @MeasurableSet _ (borel (ell2 →L[ℂ] ell2)) N := fun N hN h => by
    have h1 : @Measurable _ _ (borel (ℕ → Bool)) (borel (ell2 →L[ℂ] ell2)) fT := continuous_fT.borel_measurable
    have h2 := h1 h
    rw [show fT ⁻¹' N = {S | Branch S} from Set.ext hN] at h2
    exact branch_not_borel h2
  exact ⟨key _ mem_hasHyp, key _ fun S => ⟨fun h => (mem_hasHyp S).1 h.1, fun h => ⟨(mem_hasHyp S).2 h, spectrum_fT S⟩⟩⟩

/-- **Theorem A** for hyperinvariant subspaces, for all coarser topologies. -/
theorem hyp_not_borel_coarser : stmt_hyp_coarser := by
  intro t ht
  exact ⟨fun h => hyp_not_borel.1 (borel_anti ht _ h), fun h => hyp_not_borel.2 (borel_anti ht _ h)⟩

/-- **Theorem A** for hyperinvariant subspaces: every analytic subset of the Baire space is reduced to `HasHyp`. -/
theorem hyp_hard : stmt_hyp_hard := by
  intro A hA
  obtain ⟨g, hg, h⟩ := branch_hard A hA
  exact ⟨fun y => fT (g y), continuous_fT.comp hg, fun y => ⟨norm_fT_le _, spectrum_fT _⟩, fun y =>
    (h y).trans (mem_hasHyp (g y)).symm⟩

end FinInv.Tree.Hyp
