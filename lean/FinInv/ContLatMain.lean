import FinInv.ContLatExcl
import FinInv.Q81Main

/-!
# Continuous lattices of invariant subspaces on `ℓ²`

`continuous_lattice : stmt_continuous_lattice` (`FinInv/SpecContLat.lean`): for a complete lattice `L` with a countable
basis and at least two elements and a nonempty, compact and connected set `Σ ⊂ ℂ` there are an operator `T` on `ℓ²` with
`σ(T) = Σ` and an isomorphism of `L` onto `Lat T` such that all gaps are infinite-dimensional.

This is Theorem A(a) of T. S. Tomar, "Continuous lattices of invariant subspaces" (Zenodo 10.5281/zenodo.25586428) for
the space `ℓ²`, without the statements on the topology and on generating vectors. The theorem is proved in the paper;
credits for earlier cases are in `FinInv/SpecContLat.lean`.

The formal proof follows the proof in version 2 of the paper, which is for `ℓ²`. The main changes are: each graph step
treats one relation `i ≤ sup J` and links one block of `J` to the others, without a telescoping sum; the splitting step
uses new blocks, so several blocks can have the same label; instead of the operators `Π_f` of the paper, each step gives
for a vector orthogonal to the blocks with `low i ≤ f` a close vector of the next level with the same property; and an
ultrafilter replaces the subsequences in Lemma 6.3. The condition on the dimension of the blocks is weaker. The paper
credits the graph step, the test step, the recursion and the main steps of the exclusion of further subspaces to H. Liu
and Q. Guo; the normal step is taken there from "Operators with finitely many invariant subspaces" and goes back to the
draft "Spectra of transitive contractions and Halmos's third problem", which has no author's name.

* `continuous_normalized`: the case `0 ∈ Σ ⊆ {|z| ≤ 1/8}`, if polynomials that vanish at `0` can be made small on `Σ`.
  The operator is the limit operator of a sequence of steps (`FinInv/ContLatSched.lean`) for an enumeration of the
  nonzero elements of the basis and a sequence that comes close to every point of `Σ` infinitely often.
* `continuous_lattice`: `Σ` is replaced by `α (Σ - a)` with a small `α > 0`, where `a ∈ Σ` has maximal distance from a
  point `z₀ ≠ a`. Then a closed disc contains `Σ` and has `a` on its boundary, and `Q81.peak_of_disc` and
  `Q81.small_of_peak` give the small polynomials.
-/

set_option linter.unusedSectionVars false

namespace FinInv.ContLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP ISP.Base41

universe u

/-- The theorem for sets `Σ` in normal position. -/
theorem continuous_normalized {L : Type u} [CompleteLattice L] [Nontrivial L] (hL : HasCountableBasis L) {Sig : Set ℂ}
    (hSc : IsCompact Sig) (hS : IsConnected Sig) (h0 : (0 : ℂ) ∈ Sig) (h8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8)
    (hJ : SmallPoly Sig 0) : RealizedWith L Sig := by
  obtain ⟨B, hBc, hB⟩ := hL
  -- an enumeration of the nonzero elements of the basis
  obtain ⟨en, hen⟩ : ∃ en : ℕ → L, B \ {⊥} = Set.range en := by
    refine (hBc.mono Set.sdiff_subset).exists_eq_range ?_
    obtain ⟨b, hb, hb0, -⟩ := exists_ne_bot_between hB (top_ne_bot (α := L)) (bot_wayBelow ⊤)
    exact ⟨b, hb, hb0⟩
  have hen0 : ∀ c, en c ≠ ⊥ := fun c => by
    have h1 : en c ∈ B \ {⊥} := by rw [hen]; exact ⟨c, rfl⟩
    exact h1.2
  have hen1 : ∀ b ∈ B, b ≠ ⊥ → ∃ c, en c = b := fun b hb hb0 => by
    have h1 : b ∈ B \ {⊥} := ⟨hb, hb0⟩
    rwa [hen] at h1
  obtain ⟨ζ, hζ1, hζ2⟩ := exists_points hS.nonempty
  obtain ⟨𝒮⟩ := exists_sched hB hJ hS h0 h8 hen0 hζ1
  obtain ⟨e⟩ := exists_emb 𝒮.tow
  obtain ⟨E, hE⟩ := exists_iso e hB hen1
  refine ⟨e.T, e.spectrum_eq hSc.isClosed h0 (𝒮.exists_near fun z hz ε hε N => ?_), E, fun a b hab => ?_⟩
  · obtain ⟨m, hm, -, h1⟩ := hζ2 z hz ε hε N
    exact ⟨m, hm, h1⟩
  · rw [hE, hE]
    exact not_finiteDimensional_HF e hB hen1 hab

/-- `L` is realized with `Σ` if it is realized with `α (Σ - a)`, `α ≠ 0`. -/
theorem RealizedWith.affine {L : Type u} [PartialOrder L] {Sig : Set ℂ} {α : ℂ} (hα : α ≠ 0) (a : ℂ)
    (h : RealizedWith L ((fun z => α * (z - a)) '' Sig)) : RealizedWith L Sig := by
  obtain ⟨T, hT, E, hE⟩ := h
  have hLat : Lat (α⁻¹ • T + a • 1) = Lat T := Lat_smul_add T (inv_ne_zero hα) a
  refine ⟨α⁻¹ • T + a • 1, ?_, E.trans (Set.orderIsoOfEq _ _ hLat.symm), fun f g hfg => hE f g hfg⟩
  ext z
  rw [mem_spectrum_affine T hα a z, hT]
  refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
  rintro ⟨w, hw, hwz⟩
  have h1 : w - a = z - a := mul_left_cancel₀ hα hwz
  rwa [← sub_left_inj.1 h1]

/-- **Continuous lattices with a countable basis**: Theorem A(a) of the paper for `ℓ²`, without the statements on the
topology and on generating vectors. -/
theorem continuous_lattice : stmt_continuous_lattice.{u} := by
  intro L _ _ hL Sig hSc hS
  obtain ⟨s₀, hs₀⟩ := hS.nonempty
  obtain ⟨a, ha, hmax⟩ := hSc.exists_isMaxOn hS.nonempty
    (f := fun z : ℂ => ‖z - (s₀ + 1)‖) (continuous_id.sub continuous_const).norm.continuousOn
  have hmax' : ∀ z ∈ Sig, ‖z - (s₀ + 1)‖ ≤ ‖a - (s₀ + 1)‖ := fun z hz => hmax hz
  have hne : a ≠ s₀ + 1 := fun h => by
    have h1 := hmax' s₀ hs₀
    have h2 : s₀ - (s₀ + 1) = -1 := by ring
    rw [h2, norm_neg, norm_one, h, sub_self, norm_zero] at h1
    linarith
  have hJ : SmallPoly Sig a := small_of_peak Sig a hSc (peak_of_disc Sig a (s₀ + 1) hne hmax')
  obtain ⟨R, hR⟩ := hSc.isBounded.subset_closedBall a
  have hR' : ∀ z ∈ Sig, ‖z - a‖ ≤ R := fun z hz => by
    rw [← dist_eq_norm]
    exact hR hz
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR' a ha)
  set α : ℝ := 1 / (8 * (R + 1)) with hα
  have hα0 : 0 < α := by positivity
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα0.ne'
  have hφ : Continuous fun z : ℂ => (α : ℂ) * (z - a) := continuous_const.mul (continuous_id.sub continuous_const)
  refine RealizedWith.affine hαc a (continuous_normalized hL (hSc.image hφ) (hS.image _ hφ.continuousOn)
    ⟨a, ha, by simp⟩ ?_ (smallPoly_image hαc hJ))
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le]
  calc α * ‖z - a‖ ≤ α * (R + 1) := mul_le_mul_of_nonneg_left ((hR' z hz).trans (by linarith)) hα0.le
    _ = 1 / 8 := by rw [hα]; field_simp

end FinInv.ContLat
