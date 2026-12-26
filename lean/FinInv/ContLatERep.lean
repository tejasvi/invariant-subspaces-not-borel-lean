import FinInv.ContLatEBase
import FinInv.ContLatMain

/-!
# Which meet-continuous lattices occur

* `latB : stmt_latB`: on inner product spaces `LatB T` is `Lat T`.
* `isRepresentation_of_iso`: an isomorphism of `L` onto `LatB T` is a representation of `L`: intersections and closed
  spans of closed invariant subspaces are closed and invariant, and an order isomorphism preserves infima and suprema.
* `latB_conj`: if `V : X' ≃ X` is a linear homeomorphism, then `LatB (V⁻¹ T V)` is isomorphic to `LatB T`. With
  `X' = ULift ell2` this gives `OccursOnEll2.banach`: a lattice that occurs on `ℓ²` occurs on a Banach space in every
  universe.
* `theoremE : stmt_theoremE`: **Theorem E**. Let (i') be the added statement `RealizedWithAll L`. (iii) implies (i') by
  Lemma 12.2 (`lem_base`) and the theorem on continuous lattices with a countable basis (`continuous_lattice`); (i')
  implies (i) with the spectrum `{0}`; (i) implies (ii) by the two lemmas above; and (ii) implies (iii) by
  `continuous_of_representation`.
-/

namespace FinInv.ContLat

open ISP

universe u v w

/-- On inner product spaces `LatB` is `ISP.Lat`. -/
theorem latB : stmt_latB.{v} := fun _ _ _ _ => rfl

section Rep

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X}

theorem iInf_mem_latB {ι : Type u} (S : Set ι) {Y : ι → Submodule ℂ X} (hY : ∀ b, Y b ∈ LatB T) :
    ⨅ b ∈ S, Y b ∈ LatB T := by
  constructor
  · simp only [Submodule.coe_iInf]
    exact isClosed_iInter fun b => isClosed_iInter fun _ => (hY b).1
  · intro x hx
    simp only [Submodule.mem_iInf] at hx ⊢
    exact fun b hb => (hY b).2 x (hx b hb)

theorem closure_iSup_mem_latB {ι : Type u} (S : Set ι) {Y : ι → Submodule ℂ X} (hY : ∀ b, Y b ∈ LatB T) :
    (⨆ b ∈ S, Y b).topologicalClosure ∈ LatB T := by
  refine ⟨Submodule.isClosed_topologicalClosure _, fun x hx => ?_⟩
  have h1 : (⨆ b ∈ S, Y b).topologicalClosure ≤
      (⨆ b ∈ S, Y b).topologicalClosure.comap (T : X →ₗ[ℂ] X) := by
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun b hb y hy => ?_) ?_
    · exact Submodule.le_topologicalClosure _ (le_iSup₂ (f := fun b (_ : b ∈ S) => Y b) b hb ((hY b).2 y hy))
    · exact (Submodule.isClosed_topologicalClosure (⨆ b ∈ S, Y b)).preimage T.continuous
  exact h1 hx

/-- An isomorphism of `L` onto `LatB T` is a representation. -/
theorem isRepresentation_of_iso {L : Type u} [CompleteLattice L] (e : L ≃o ↥(LatB T)) :
    IsRepresentation fun b => (e b : Submodule ℂ X) := by
  have hY : ∀ b, (e b : Submodule ℂ X) ∈ LatB T := fun b => (e b).2
  have hle : ∀ b c, (e b : Submodule ℂ X) ≤ e c ↔ b ≤ c := fun b c => e.le_iff_le
  refine ⟨fun b => (hY b).1, hle, fun M _ => le_antisymm ?_ ?_, fun M _ => le_antisymm ?_ ?_⟩
  · exact le_iInf₂ fun b hb => (hle _ _).2 (sInf_le hb)
  · obtain ⟨c, hc⟩ := e.surjective ⟨_, iInf_mem_latB M hY⟩
    have hc' : (e c : Submodule ℂ X) = ⨅ b ∈ M, (e b : Submodule ℂ X) := congrArg Subtype.val hc
    rw [← hc']
    refine (hle _ _).2 (le_sInf fun b hb => (hle _ _).1 ?_)
    rw [hc']
    exact iInf₂_le b hb
  · obtain ⟨c, hc⟩ := e.surjective ⟨_, closure_iSup_mem_latB M hY⟩
    have hc' : (e c : Submodule ℂ X) = (⨆ b ∈ M, (e b : Submodule ℂ X)).topologicalClosure := congrArg Subtype.val hc
    rw [← hc']
    refine (hle _ _).2 (sSup_le fun b hb => (hle _ _).1 ?_)
    rw [hc']
    exact (le_iSup₂ (f := fun b (_ : b ∈ M) => (e b : Submodule ℂ X)) b hb).trans (Submodule.le_topologicalClosure _)
  · exact Submodule.topologicalClosure_minimal _ (iSup₂_le fun b hb => (hle _ _).2 (le_sSup hb)) (hY _).1

end Rep

section Transport

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X] {X' : Type w} [NormedAddCommGroup X'] [NormedSpace ℂ X']

/-- The operator `V⁻¹ T V`. -/
def conj (V : X' ≃L[ℂ] X) (T : X →L[ℂ] X) : X' →L[ℂ] X' := (V.symm : X →L[ℂ] X').comp (T.comp (V : X' →L[ℂ] X))

theorem conj_apply (V : X' ≃L[ℂ] X) (T : X →L[ℂ] X) (x : X') : conj V T x = V.symm (T (V x)) := rfl

/-- The closed invariant subspaces of `V⁻¹ T V` are the preimages under `V` of those of `T`. -/
def latB_conj (V : X' ≃L[ℂ] X) (T : X →L[ℂ] X) : ↥(LatB T) ≃o ↥(LatB (conj V T)) where
  toFun M := ⟨(M : Submodule ℂ X).comap (V : X' →ₗ[ℂ] X), M.2.1.preimage V.continuous, fun x hx => by
    change V (V.symm (T (V x))) ∈ (M : Submodule ℂ X)
    rw [V.apply_symm_apply]
    exact M.2.2 _ hx⟩
  invFun N := ⟨(N : Submodule ℂ X').comap (V.symm : X →ₗ[ℂ] X'), N.2.1.preimage V.symm.continuous, fun x hx => by
    have h1 := N.2.2 _ hx
    change V.symm (T (V (V.symm x))) ∈ (N : Submodule ℂ X') at h1
    rw [V.apply_symm_apply] at h1
    exact h1⟩
  left_inv M := by
    ext x
    change V (V.symm x) ∈ (M : Submodule ℂ X) ↔ x ∈ (M : Submodule ℂ X)
    rw [V.apply_symm_apply]
  right_inv N := by
    ext x
    change V.symm (V x) ∈ (N : Submodule ℂ X') ↔ x ∈ (N : Submodule ℂ X')
    rw [V.symm_apply_apply]
  map_rel_iff' {M N} := by
    refine ⟨fun h x hx => ?_, fun h x hx => h hx⟩
    have h1 : V (V.symm x) ∈ (N : Submodule ℂ X) := h (show V (V.symm x) ∈ (M : Submodule ℂ X) by
      rw [V.apply_symm_apply]
      exact hx)
    rwa [V.apply_symm_apply] at h1

end Transport

/-- A lattice that occurs on `ℓ²` occurs on a Banach space in every universe. -/
theorem OccursOnEll2.banach {L : Type u} [PartialOrder L] (h : OccursOnEll2 L) : OccursOnBanach.{u, v} L := by
  obtain ⟨T, ⟨e⟩⟩ := h
  let V : ULift.{v} ell2 ≃L[ℂ] ell2 := ContinuousLinearEquiv.ulift
  exact ⟨ULift.{v} ell2, inferInstance, inferInstance, inferInstance, conj V T, ⟨e.trans (latB_conj V T)⟩⟩

theorem OccursOnBanach.hasRepresentation {L : Type u} [CompleteLattice L] (h : OccursOnBanach.{u, v} L) :
    HasRepresentation.{u, v} L := by
  obtain ⟨X, i1, i2, i3, T, ⟨e⟩⟩ := h
  exact ⟨X, i1, i2, i3, _, isRepresentation_of_iso e⟩

theorem HasRepresentation.continuous {L : Type u} [CompleteLattice L] (h : HasRepresentation.{u, v} L)
    (hM : IsMeetContinuous L) (hU : HasCountableJoinDense L) : IsContinuousLattice L := by
  obtain ⟨X, i1, i2, i3, Y, hY⟩ := h
  exact continuous_of_representation hM hU hY

theorem RealizedWithAll.occursOnEll2 {L : Type u} [PartialOrder L] (h : RealizedWithAll L) : OccursOnEll2 L := by
  obtain ⟨T, -, e, -⟩ := h {0} isCompact_singleton isConnected_singleton
  exact ⟨T, ⟨e⟩⟩

/-- **Theorem E.** -/
theorem theoremE : stmt_theoremE.{u, v} := by
  intro L _ _ hM hU
  tfae_have 4 → 2 := fun h => continuous_lattice L ((lem_base L h).2 hU)
  tfae_have 2 → 1 := RealizedWithAll.occursOnEll2
  tfae_have 1 → 3 := fun h => h.banach.hasRepresentation
  tfae_have 3 → 4 := fun h => h.continuous hM hU
  tfae_finish

end FinInv.ContLat
