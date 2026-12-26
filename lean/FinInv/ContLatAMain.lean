import FinInv.ContLatATop
import FinInv.ContLatAGen
import FinInv.ContLatMain

/-!
# Theorem A(a) for `ℓ²`, with the topology and the generating vectors

`theoremA : stmt_theoremA` (`FinInv/SpecContLatA.lean`): for a complete lattice `L` with a countable basis and at least
two elements and a nonempty, compact and connected set `Σ ⊂ ℂ` there is an operator `T` on `ℓ²` with `σ(T) = Σ` and
`L ≅ Lat T` such that all gaps are infinite-dimensional, every isomorphism of `L` onto `Lat T` is a homeomorphism for
the Lawson topology and the Wijsman topology, and every closed invariant subspace is the closed linear span of the
orbit of one vector.

* `full_normalized`: the case `0 ∈ Σ ⊆ {|z| ≤ 1/8}`, if polynomials that vanish at `0` can be made small on `Σ`. The
  operator is the one of `continuous_normalized` (`FinInv/ContLatMain.lean`): the limit operator of a sequence of steps.
  The two new properties are `isHomeomorph_iso` (`FinInv/ContLatATop.lean`) and `exists_generator`
  (`FinInv/ContLatAGen.lean`). Their proofs differ from those of the paper: a weak limit along an ultrafilter replaces
  the subsequences and the operators `Θ_n`, and a small perturbation replaces the exact projections.
* `FullyRealizedWith.affine`: `Lat (c T + a) = Lat T` for `c ≠ 0`, and the Wijsman topology and the closed linear spans
  of the orbits depend only on `Lat T`.
* `theoremA`: the reduction to the normalized case is that of `continuous_lattice`.
* `FullyRealizedWith.realizedWith`: the statement contains `RealizedWith` of `FinInv/SpecContLat.lean`.
-/

namespace FinInv.ContLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP ISP.Base41

universe u

/-- The theorem for sets `Σ` in normal position. -/
theorem full_normalized {L : Type u} [CompleteLattice L] [Nontrivial L] (hL : HasCountableBasis L) {Sig : Set ℂ}
    (hSc : IsCompact Sig) (hS : IsConnected Sig) (h0 : (0 : ℂ) ∈ Sig) (h8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8)
    (hJ : SmallPoly Sig 0) : FullyRealizedWith L Sig := by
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
  refine ⟨e.T, e.spectrum_eq hSc.isClosed h0 (𝒮.exists_near fun z hz ε hε N => ?_), ⟨E, fun a b hab => ?_⟩,
    isHomeomorph_iso e hB hen1, fun M hM => exists_generator e hB hen1 hBc hM⟩
  · obtain ⟨m, hm, -, h1⟩ := hζ2 z hz ε hε N
    exact ⟨m, hm, h1⟩
  · rw [hE, hE]
    exact not_finiteDimensional_HF e hB hen1 hab

theorem FullyRealizedWith.affine {L : Type u} [PartialOrder L] {Sig : Set ℂ} {α : ℂ} (hα : α ≠ 0) (a : ℂ)
    (h : FullyRealizedWith L ((fun z => α * (z - a)) '' Sig)) : FullyRealizedWith L Sig := by
  obtain ⟨T, hT, h1, h2, h3⟩ := h
  have hLat : Lat (α⁻¹ • T + a • 1) = Lat T := Lat_smul_add T (inv_ne_zero hα) a
  refine ⟨α⁻¹ • T + a • 1, ?_, ?_⟩
  · ext z
    rw [mem_spectrum_affine T hα a z, hT]
    refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
    rintro ⟨w, hw, hwz⟩
    have h4 : w - a = z - a := mul_left_cancel₀ hα hwz
    rwa [← sub_left_inj.1 h4]
  · simp only [orbitSpan_congr hLat]
    rw [hLat]
    exact ⟨h1, h2, h3⟩

theorem FullyRealizedWith.realizedWith {L : Type u} [PartialOrder L] {Sig : Set ℂ} (h : FullyRealizedWith L Sig) :
    RealizedWith L Sig := by
  obtain ⟨T, h1, h2, -⟩ := h
  exact ⟨T, h1, h2⟩

/-- **Theorem A(a)** for `ℓ²`. -/
theorem theoremA : stmt_theoremA.{u} := by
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
  refine FullyRealizedWith.affine hαc a (full_normalized hL (hSc.image hφ) (hS.image _ hφ.continuousOn)
    ⟨a, ha, by simp⟩ ?_ (smallPoly_image hαc hJ))
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le]
  calc α * ‖z - a‖ ≤ α * (R + 1) := mul_le_mul_of_nonneg_left ((hR' z hz).trans (by linarith)) hα0.le
    _ = 1 / 8 := by rw [hα]; field_simp

end FinInv.ContLat
