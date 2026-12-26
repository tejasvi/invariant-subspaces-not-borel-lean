import FinInv.SpecContLatB
import FinInv.ContLatERep
import FinInv.ContLatAMain

/-!
# Realization, and embeddings into the subspaces of a separable space

* `fullyRealizedWithAll_of_basis`, `FullyRealizedWithAll.occursOnEll2`: consequences of Theorem A(a) for `ℓ²`.
* `OccursOnEll2.hasSeparableEmbedding`: `ℓ²` is separable, and so is its copy in every universe.
* `exists_dense_near`: let `N` and `N'` be subspaces, `N'` closed, `N ≰ N'`, and let `x_k` be a dense sequence. For
  all small `ε > 0` there is `k` with `dist(x_k, N) < ε < dist(x_k, N')`. In the proofs of Theorem B and of Corollary
  F(a) this is used in place of functionals and the weak* topology of the dual ball in the paper.
-/

namespace FinInv.ContLat

open ISP TopologicalSpace

universe u v

theorem fullyRealizedWithAll_of_basis {L : Type u} [CompleteLattice L] [Nontrivial L] (h : HasCountableBasis L) :
    FullyRealizedWithAll L := theoremA L h

theorem FullyRealizedWithAll.occursOnEll2 {L : Type u} [PartialOrder L] (h : FullyRealizedWithAll L) :
    OccursOnEll2 L := by
  obtain ⟨T, -, ⟨e, -⟩, -⟩ := h {0} isCompact_singleton isConnected_singleton
  exact ⟨T, ⟨e⟩⟩

theorem separableSpace_ell2 : SeparableSpace ell2 := by
  rw [← isSeparable_univ_iff]
  have h1 := ((Set.countable_range (default : HilbertBasis ℕ ℂ ell2)).isSeparable.span (R := ℂ)).closure
  rwa [← Submodule.topologicalClosure_coe, (default : HilbertBasis ℕ ℂ ell2).dense_span, Submodule.top_coe] at h1

theorem OccursOnEll2.hasSeparableEmbedding {L : Type u} [PartialOrder L] (h : OccursOnEll2 L) :
    HasSeparableEmbedding.{u, v} L := by
  obtain ⟨T, ⟨e⟩⟩ := h
  have _ := separableSpace_ell2
  let V : ULift.{v} ell2 ≃L[ℂ] ell2 := ContinuousLinearEquiv.ulift
  have hsep : SeparableSpace (ULift.{v} ell2) := V.symm.surjective.denseRange.separableSpace V.symm.continuous
  let E : L ≃o ↥(LatB (conj V T)) := e.trans (latB_conj V T)
  exact ⟨ULift.{v} ell2, inferInstance, inferInstance, inferInstance, hsep, fun b => (E b : Submodule ℂ _),
    fun b => (E b).2.1, fun b c => E.le_iff_le⟩

section Dense

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : ℕ → X}

theorem exists_dense_near (hx : DenseRange x) {N N' : Submodule ℂ X} (hN' : IsClosed (N' : Set X)) (h : ¬ N ≤ N') :
    ∃ D > 0, ∀ ε > 0, 2 * ε ≤ D → ∃ k, Metric.infDist (x k) (N : Set X) < ε ∧
      ε < Metric.infDist (x k) (N' : Set X) := by
  obtain ⟨u, hu, hu'⟩ := IsConcreteLE.not_le_iff_exists.1 h
  refine ⟨_, (hN'.notMem_iff_infDist_pos ⟨0, N'.zero_mem⟩).1 hu', fun ε hε h1 => ?_⟩
  obtain ⟨k, hk⟩ := hx.exists_dist_lt u hε
  refine ⟨k, lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hu) (by rwa [dist_comm]), ?_⟩
  have h2 := Metric.infDist_le_infDist_add_dist (s := (N' : Set X)) (x := u) (y := x k)
  linarith

/-- Distances from a larger subspace are smaller. -/
theorem infDist_anti {N N' : Submodule ℂ X} (h : N ≤ N') (y : X) :
    Metric.infDist y (N' : Set X) ≤ Metric.infDist y (N : Set X) :=
  Metric.infDist_le_infDist_of_subset h ⟨0, N.zero_mem⟩

end Dense

end FinInv.ContLat
