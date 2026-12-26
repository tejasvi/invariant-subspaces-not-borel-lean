import FinInv.SpecTreeA
import FinInv.TreeHyp
import FinInv.TreeHypUp

/-!
# Theorem A as in the paper

`theoremA : stmt_theoremA` (`FinInv/SpecTreeA.lean`), from the theorems in `FinInv/TreeMain.lean`,
`FinInv/TreeUpper.lean`, `FinInv/TreeHyp.lean` and `FinInv/TreeHypUp.lean`.

* `exists_code_map`: let `Y` be a Polish space in which the sets that are open and closed form a basis. There is a
  continuous injective map of `Y` into the Baire space. A countable subfamily `U_0, U_1, …` is still a basis; the map is
  `y ↦ (1_{U_n}(y))_n`.
* `reduce`: so every reduction for the analytic subsets of the Baire space gives one for the analytic subsets of `Y`.
  The image of an analytic set under this map is analytic.
* `not_borel_wot`: for the weak operator topology in particular.
-/

namespace FinInv.Tree.ThmA

open ISP FinInv.CompLat MeasureTheory Classical

universe u

/-- **An injective map into the Baire space.** -/
theorem exists_code_map (Y : Type u) [TopologicalSpace Y] [PolishSpace Y]
    (hY : TopologicalSpace.IsTopologicalBasis {s : Set Y | IsClopen s}) :
    ∃ h : Y → ℕ → ℕ, Continuous h ∧ Function.Injective h := by
  obtain ⟨b, hb, hbc, hbb⟩ := hY.exists_countable
  obtain ⟨U, hU⟩ := (hbc.insert (∅ : Set Y)).exists_eq_range (Set.insert_nonempty _ _)
  have hUc : ∀ n, IsClopen (U n) := fun n => by
    have h1 : U n ∈ insert (∅ : Set Y) b := hU ▸ Set.mem_range_self n
    rcases Set.mem_insert_iff.1 h1 with h1 | h1
    · rw [h1]
      exact isClopen_empty
    · exact hb h1
  refine ⟨fun y n => if y ∈ U n then 1 else 0, continuous_pi fun n => ?_, fun y z hyz => ?_⟩
  · refine continuous_const.if (fun a ha => ?_) continuous_const
    have h1 : frontier {x | x ∈ U n} = ∅ := (hUc n).frontier_eq
    rw [h1] at ha
    exact absurd ha (Set.notMem_empty a)
  · by_contra hne
    obtain ⟨V, hV, hyV, hVz⟩ := hbb.exists_subset_of_mem_open (show y ∈ ({z}ᶜ : Set Y) from hne)
      isOpen_compl_singleton
    obtain ⟨n, hn⟩ : V ∈ Set.range U := hU ▸ Set.mem_insert_of_mem _ hV
    have h1 := congrFun hyz n
    dsimp only at h1
    rw [hn, ite_eq_left hyV, ite_eq_right fun h2 => hVz h2 rfl] at h1
    exact one_ne_zero h1

/-- **From the Baire space to all zero-dimensional Polish spaces.** -/
theorem reduce {X : Set (ell2 →L[ℂ] ell2)}
    (hX : ∀ A : Set (ℕ → ℕ), AnalyticSet A → ∃ g : (ℕ → ℕ) → (ell2 →L[ℂ] ell2), Continuous g ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      ∀ y, y ∈ A ↔ g y ∈ X)
    (Y : Type u) [TopologicalSpace Y] [PolishSpace Y]
    (hY : TopologicalSpace.IsTopologicalBasis {s : Set Y | IsClopen s}) (A : Set Y) (hA : AnalyticSet A) :
    ∃ g : Y → (ell2 →L[ℂ] ell2), Continuous g ∧ (∃ C : ℝ, ∀ y, ‖g y‖ ≤ C) ∧ ∀ y, y ∈ A ↔ g y ∈ X := by
  obtain ⟨h, h1, h2⟩ := exists_code_map Y hY
  obtain ⟨g, h3, h4, h5⟩ := hX (h '' A) (hA.image_of_continuous h1)
  exact ⟨fun y => g (h y), h3.comp h1, ⟨1, fun y => h4 (h y)⟩, fun y => (h2.mem_set_image).symm.trans (h5 (h y))⟩

/-- **Theorem A.** -/
theorem theoremA : stmt_theoremA.{u} := by
  obtain ⟨a1, a2, a3⟩ := upper
  obtain ⟨b1, b2, b3⟩ := Hyp.hyp_upper
  refine ⟨⟨⟨⟨a1, fun R => (a3 R).1⟩, reduce fun A hA => ?_⟩, not_borel.1, fun t ht => (not_borel_coarser t ht).1⟩,
    ⟨⟨⟨b1, fun R => (b3 R).1⟩, reduce fun A hA => ?_⟩, Hyp.hyp_not_borel.1,
      fun t ht => (Hyp.hyp_not_borel_coarser t ht).1⟩,
    ⟨⟨⟨a2, fun R => (a3 R).2⟩, reduce fun A hA => ?_⟩, not_borel.2, fun t ht => (not_borel_coarser t ht).2⟩,
    ⟨⟨⟨b2, fun R => (b3 R).2⟩, reduce fun A hA => ?_⟩, Hyp.hyp_not_borel.2,
      fun t ht => (Hyp.hyp_not_borel_coarser t ht).2⟩⟩
  · obtain ⟨g, h1, h2, h3⟩ := hard A hA
    exact ⟨g, h1, fun y => (h2 y).1, h3⟩
  · obtain ⟨g, h1, h2, h3⟩ := Hyp.hyp_hard A hA
    exact ⟨g, h1, fun y => (h2 y).1, h3⟩
  · obtain ⟨g, h1, h2, h3⟩ := hard A hA
    exact ⟨g, h1, fun y => (h2 y).1, fun y => (h3 y).trans ⟨fun h => ⟨h, (h2 y).2⟩, fun h => h.1⟩⟩
  · obtain ⟨g, h1, h2, h3⟩ := Hyp.hyp_hard A hA
    exact ⟨g, h1, fun y => (h2 y).1, fun y => (h3 y).trans ⟨fun h => ⟨h, (h2 y).2⟩, fun h => h.1⟩⟩

/-- For the weak operator topology. -/
theorem not_borel_wot : ¬ @MeasurableSet _ (@borel _ wot) HasInv ∧ ¬ @MeasurableSet _ (@borel _ wot) HasHyp :=
  ⟨theoremA.{0}.1.2.2 wot (coarser.1.trans coarser.2), theoremA.{0}.2.1.2.2 wot (coarser.1.trans coarser.2)⟩

end FinInv.Tree.ThmA
