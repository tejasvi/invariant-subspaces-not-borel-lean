import FinInv.SpecContLatA
import FinInv.ContLatAWeak
import FinInv.ContLatExcl

/-!
# Every isomorphism of `L` onto `Lat T` is a homeomorphism

* `isCompact_lawson`: a complete lattice is compact in the Lawson topology. An ultrafilter `𝒰` converges to the supremum
  of the elements `inf A`, `A ∈ 𝒰`.
* `limL_of_le_nhds`: if `L` has a basis and an ultrafilter converges to `f` in the Lawson topology, then it converges to
  `f` in the sense of `LimL` (`FinInv/ContLatAWeak.lean`): the sets `{g : a ≪ g}` are Scott-open and the sets
  `{g : a ≤ g}` are closed.
* `t2_wijsman`: the Wijsman topology on a set of closed subspaces is Hausdorff.
* `isHomeomorph_iso`: every isomorphism `E` of `L` onto `Lat T`, for the limit operator `T` of the construction, is a
  homeomorphism. `E` is the composition of an automorphism `σ` of `L` and of `f ↦ HF f`. Way-below is preserved by `σ`,
  so `E` is continuous by `tendsto_infDist`. A continuous bijection of a compact space onto a Hausdorff space is a
  homeomorphism.
-/

set_option linter.unusedSectionVars false

namespace FinInv.ContLat

open Filter Topology ISP ISP.Base41

universe u

section Lawson

variable {L : Type u} [CompleteLattice L]

theorem isCompact_lawson : @IsCompact L (Topology.lawson L) Set.univ := by
  refine (@isCompact_iff_ultrafilter_le_nhds' L (Topology.lawson L) Set.univ).2 fun 𝒰 _ => ?_
  let D : Set L := {x | ∃ A ∈ 𝒰, x = sInf A}
  have hD : D.Nonempty := ⟨_, Set.univ, Filter.univ_mem, rfl⟩
  have hD' : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨A', hA', rfl⟩
    exact ⟨_, ⟨A ∩ A', Filter.inter_mem hA hA', rfl⟩, sInf_le_sInf Set.inter_subset_left,
      sInf_le_sInf Set.inter_subset_right⟩
  refine ⟨sSup D, Set.mem_univ _, ?_⟩
  have h1 : (𝒰 : Filter L) ≤ @nhds L (Topology.lower L) (sSup D) := by
    rw [Topology.lower, TopologicalSpace.nhds_generateFrom]
    refine le_iInf₂ fun s hs => ?_
    obtain ⟨h2, a, rfl⟩ := hs
    rw [Filter.le_principal_iff]
    refine Ultrafilter.compl_mem_iff_notMem.2 fun h3 => h2 ?_
    exact (le_sInf fun x hx => hx : a ≤ sInf (Set.Ici a)).trans (le_sSup ⟨_, h3, rfl⟩)
  have h2 : (𝒰 : Filter L) ≤ @nhds L (Topology.scott L Set.univ) (sSup D) := by
    intro s hs
    obtain ⟨U, hUs, hU, hDU⟩ := (@mem_nhds_iff L (Topology.scott L Set.univ) (sSup D) s).1 hs
    obtain ⟨h3, h4⟩ := (@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn L Set.univ _
      (Topology.scott L Set.univ) U (@Topology.IsScott.mk L Set.univ _ (Topology.scott L Set.univ) rfl)).1 hU
    obtain ⟨_, ⟨A, hA, rfl⟩, h5⟩ := h4 (Set.mem_univ D) hD hD' (isLUB_sSup D) hDU
    exact Filter.mem_of_superset hA fun x hx => hUs (h3 (sInf_le hx) h5)
  rw [Topology.lawson, nhds_inf]
  exact le_inf h1 h2

theorem isOpen_wayBelow {B : Set L} (hB : IsWayBelowBasis B) (a : L) :
    IsOpen[Topology.lawson L] {g | WayBelow a g} := by
  refine Topology.lawson_le_scott _ ?_
  refine (@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn L Set.univ _ (Topology.scott L Set.univ) _
    (@Topology.IsScott.mk L Set.univ _ (Topology.scott L Set.univ) rfl)).2 ⟨fun x y hxy hx => hx.mono le_rfl hxy, ?_⟩
  intro D _ h1 h2 b hb hab
  rw [← hb.sSup_eq] at hab
  obtain ⟨d, hd, h3⟩ := wayBelow_sSup hB h1 h2 hab
  exact ⟨d, hd, h3⟩

theorem limL_of_le_nhds {B : Set L} (hB : IsWayBelowBasis B) {𝒰 : Ultrafilter L} {f : L}
    (h : (𝒰 : Filter L) ≤ @nhds L (Topology.lawson L) f) : LimL 𝒰 (fun g => g) f := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 : {g | WayBelow a g} ∈ (𝒰 : Filter L) :=
      h (@IsOpen.mem_nhds L (Topology.lawson L) f _ (isOpen_wayBelow hB a) ha)
    filter_upwards [h1] with g hg using hg.le
  · by_contra haf
    have h1 : IsOpen[Topology.lawson L] (Set.Ici a)ᶜ :=
      Topology.lawson_le_lower _ (TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩)
    have h2 : (Set.Ici a)ᶜ ∈ (𝒰 : Filter L) := h (@IsOpen.mem_nhds L (Topology.lawson L) f _ h1 haf)
    obtain ⟨g, h3, h4⟩ := (ha.and h2).exists
    exact h4 h3

/-- Way-below is preserved by automorphisms. -/
theorem WayBelow.symm_apply (σ : L ≃o L) {a f : L} (h : WayBelow a (σ f)) : WayBelow (σ.symm a) f := by
  intro D h1 h2 h3
  have h4 : σ f ≤ sSup (σ '' D) := by
    rw [sSup_image, ← σ.map_sSup]
    exact σ.monotone h3
  obtain ⟨_, ⟨d, hd, rfl⟩, h5⟩ := h (σ '' D) (h1.image σ) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, h5, h6⟩ := h2 x hx y hy
    exact ⟨σ z, ⟨z, hz, rfl⟩, σ.monotone h5, σ.monotone h6⟩) h4
  exact ⟨d, hd, by rwa [← σ.le_iff_le, σ.apply_symm_apply]⟩

theorem LimL.map {ι : Type*} {𝒰 : Ultrafilter ι} {g : ι → L} {f : L} (h : LimL 𝒰 g f) (σ : L ≃o L) :
    LimL 𝒰 (fun i => σ (g i)) (σ f) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [h.1 _ (ha.symm_apply σ)] with i hi
    exact (σ.symm_apply_le).1 hi
  · refine (σ.symm_apply_le).1 (h.2 _ ?_)
    filter_upwards [ha] with i hi
    exact (σ.symm_apply_le).2 hi

end Lawson

/-- The Wijsman topology on a set of closed subspaces is Hausdorff. -/
theorem t2_wijsman {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {𝒩 : Set (Submodule ℂ H)}
    (h𝒩 : ∀ N ∈ 𝒩, IsClosed (N : Set H)) : @T2Space ↥𝒩 (wijsman 𝒩) := by
  let _ := wijsman 𝒩
  refine T2Space.of_injective_continuous
    (f := fun (N : ↥𝒩) (x : H) => Metric.infDist x ((N : Submodule ℂ H) : Set H)) (fun N N' h => ?_)
    continuous_induced_dom
  refine Subtype.ext (Submodule.ext fun x => ?_)
  have h1 := (h𝒩 N N.2).mem_iff_infDist_zero (x := x) ⟨0, Submodule.zero_mem _⟩
  have h2 := (h𝒩 N' N'.2).mem_iff_infDist_zero (x := x) ⟨0, Submodule.zero_mem _⟩
  have h3 : Metric.infDist x ((N : Submodule ℂ H) : Set H) = Metric.infDist x ((N' : Submodule ℂ H) : Set H) :=
    congrFun h x
  rw [← SetLike.mem_coe, h1, h3, ← h2, SetLike.mem_coe]

section Main

variable {L : Type u} [CompleteLattice L] {Sig : Set ℂ} {en : ℕ → L} {ζ : ℕ → ℂ} {𝒮 : Sched Sig en ζ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emb 𝒮.tow H)

/-- **The topology.** Every isomorphism of `L` onto `Lat T` is a homeomorphism. -/
theorem isHomeomorph_iso {B : Set L} (hB : IsWayBelowBasis B) (hen : ∀ b ∈ B, b ≠ ⊥ → ∃ c, en c = b)
    (E : L ≃o ↥(Lat e.T)) : @IsHomeomorph L ↥(Lat e.T) (Topology.lawson L) (wijsman (Lat e.T)) E := by
  obtain ⟨E₀, hE₀⟩ := exists_iso e hB hen
  let σ : L ≃o L := E.trans E₀.symm
  have hσ : ∀ g, (E g : Submodule ℂ H) = HF e (σ g) := fun g => by
    rw [← hE₀]
    exact congrArg Subtype.val (E₀.apply_symm_apply (E g)).symm
  let _ := Topology.lawson L
  let _ := wijsman (Lat e.T)
  have _ : CompactSpace L := ⟨isCompact_lawson⟩
  have _ : T2Space ↥(Lat e.T) := t2_wijsman fun N hN => hN.1
  refine isHomeomorph_iff_continuous_bijective.2 ⟨?_, E.bijective⟩
  refine continuous_induced_rng.2 (continuous_pi fun x => ?_)
  refine continuous_iff_ultrafilter.2 fun f 𝒰 h𝒰 => ?_
  have h1 := tendsto_infDist e ((limL_of_le_nhds hB h𝒰).map σ) x
  simp only [← hσ] at h1
  exact h1

end Main

end FinInv.ContLat
