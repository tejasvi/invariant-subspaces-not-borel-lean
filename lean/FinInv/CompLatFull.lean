import FinInv.CompLatKComm
import FinInv.CompLatRed

/-!
# Compact lattices of invariant subspaces, the full theorem

`theorem11_full : stmt_theorem11_full` (`FinInv/SpecCompLatFull.lean`): this is Theorem 1.1 of T. S. Tomar, "Compact
lattices of invariant subspaces", version 3, with a statement on idempotents that is not in the paper.

The operator is the limit of a run of the recursion in `FinInv/CompLatKRun.lean`, which contains part (e) of Proposition
4.6. `σ(T) = Σ` holds by the choice of the points `ζ_n` (`exists_limit2`). All other assertions except that on the
commutant are proved in the files `FinInv/CompLat*.lean` for the limit of every run (`isoLat`, `isHomeomorph_isoLat`,
`not_finiteDimensional_Hz`, `eq_zero_or_one_of_idem`, `eq_bot_or_top_of_reducing`). The statement on the commutant is
`mem_polyWOT` in `FinInv/CompLatKComm.lean`.

* `RealizedF.affine`, `theorem11_full`: the reduction to sets `Σ` in normal position is that of `theorem11`.
* `theorem11_red_of_full`: the statement contains `stmt_theorem11_red`.
* `mem_polyWOT_iff`: `polyWOT T` is the closure of the set of the polynomials in `T` in Mathlib's weak operator
  topology.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Filter Topology FinInv.Base0 FinInv.Q81 FinInv.ContLat ISP ISP.Base41 Classical Polynomial

universe u

/-! ### The theorem -/

/-- The assertion of the theorem for `X` and `Σ`. -/
def RealizedF (X : Type u) [TopologicalSpace X] [PartialOrder X] (Sig : Set ℂ) : Prop :=
  ∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧
    (∃ e : X ≃o ↥(Lat T), @IsHomeomorph X ↥(Lat T) _ (strongLat T) e ∧
      ∀ a b, a < b → ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ)) ∧
    (∀ B : ell2 →L[ℂ] ell2, B * T = T * B → B ∈ polyWOT T) ∧
    (∀ E : ell2 →L[ℂ] ell2, E * E = E → E * T = T * E → E = 0 ∨ E = 1) ∧
    ∀ M : Submodule ℂ ell2, M ∈ Lat T → Mᗮ ∈ Lat T → M = ⊥ ∨ M = ⊤

/-- The theorem for sets `Σ` in normal position. -/
theorem normalized_full {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] [Nontrivial X]
    (hX : IsCompactOrderedLattice X) {Sig : Set ℂ} (hSk : IsCompact Sig) (hSc : IsConnected Sig) (h0 : (0 : ℂ) ∈ Sig)
    (h8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) (hJ : SmallPoly Sig 0) : RealizedF X Sig := by
  obtain ⟨χ, hχ⟩ := functions X hX
  have _ : Fact (IsDetermining χ) := ⟨hχ⟩
  have _ := hX.compact
  have _ := hX.orderClosed
  obtain ⟨ζ, R, e, hR, hT⟩ := exists_limit2 (χ := χ) hX hJ hSc hSk.isClosed h0 h8
  exact ⟨e.T, hT, ⟨isoLat e, isHomeomorph_isoLat e, fun a b hab => not_finiteDimensional_Hz e hab⟩,
    fun B hB => mem_polyWOT e hR hB, fun A hA hAT => eq_zero_or_one_of_idem e hA hAT,
    fun M hM hM' => eq_bot_or_top_of_reducing e hM hM'⟩

/-- The polynomials in `T` are polynomials in `α⁻¹ T + a`. -/
theorem polyWOT_affine {T : ell2 →L[ℂ] ell2} {α : ℂ} (hα : α ≠ 0) (a : ℂ) : polyWOT T ⊆ polyWOT (α⁻¹ • T + a • 1) := by
  intro B hB s ε hε
  obtain ⟨q, hq⟩ := hB s ε hε
  refine ⟨q.comp (C α * (X - C a)), fun p hp => ?_⟩
  have h1 : aeval (α⁻¹ • T + a • (1 : ell2 →L[ℂ] ell2)) (C α * (X - C a)) = T := by
    rw [map_mul, map_sub, aeval_X, aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      add_sub_cancel_right, smul_mul_assoc, one_mul, smul_inv_smul₀ hα]
  rw [aeval_comp, h1]
  exact hq p hp

theorem RealizedF.affine {X : Type u} [TopologicalSpace X] [PartialOrder X] {Sig : Set ℂ} {α : ℂ} (hα : α ≠ 0) (a : ℂ)
    (h : RealizedF X ((fun z => α * (z - a)) '' Sig)) : RealizedF X Sig := by
  obtain ⟨T, hT, h1, h4, h2, h3⟩ := h
  have hLat : Lat (α⁻¹ • T + a • 1) = Lat T := Lat_smul_add T (inv_ne_zero hα) a
  refine ⟨α⁻¹ • T + a • 1, ?_, ?_, fun B hB => polyWOT_affine hα a (h4 B (comm_of_affine hα a hB)),
    fun A hA hAT => h2 A hA (comm_of_affine hα a hAT),
    fun M hM hM' => h3 M (hLat ▸ hM) (hLat ▸ hM')⟩
  · ext z
    rw [mem_spectrum_affine T hα a z, hT]
    refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
    rintro ⟨w, hw, hwz⟩
    have h5 : w - a = z - a := mul_left_cancel₀ hα hwz
    rwa [← sub_left_inj.1 h5]
  · rw [strongLat_eq] at h1 ⊢
    rw [hLat]
    exact h1

/-- **Theorem 1.1**, with a statement on idempotents. -/
theorem theorem11_full : stmt_theorem11_full.{u} := by
  intro X _ _ _ hX Sig hSc hS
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
  obtain ⟨r, hr⟩ := hSc.isBounded.subset_closedBall a
  have hr' : ∀ z ∈ Sig, ‖z - a‖ ≤ r := fun z hz => by
    rw [← dist_eq_norm]
    exact hr hz
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr' a ha)
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 / (8 * (r + 1)) := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hα]
    positivity
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα0.ne'
  have hφ : Continuous fun z : ℂ => (α : ℂ) * (z - a) := continuous_const.mul (continuous_id.sub continuous_const)
  let _ := hX.lattice
  let _ := hX.boundedOrder
  refine RealizedF.affine hαc a (normalized_full hX (hSc.image hφ) (hS.image _ hφ.continuousOn)
    ⟨a, ha, by simp⟩ ?_ (smallPoly_image hαc hJ))
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le]
  calc α * ‖z - a‖ ≤ α * (r + 1) := mul_le_mul_of_nonneg_left ((hr' z hz).trans (by linarith)) hα0.le
    _ = 1 / 8 := by rw [hα]; field_simp

/-- The statement contains `stmt_theorem11_red`. -/
theorem theorem11_red_of_full (h : stmt_theorem11_full.{u}) : stmt_theorem11_red.{u} := fun X _ _ _ hX Sig h1 h2 => by
  obtain ⟨T, hT, h3, -, h4, h5⟩ := h X hX Sig h1 h2
  exact ⟨T, hT, h3, h4, h5⟩

/-! ### The weak operator topology -/

/-- The closure in a product of copies of `ℂ`. -/
theorem mem_closure_pi_iff {J : Type*} {S : Set (J → ℂ)} {y : J → ℂ} :
    y ∈ closure S ↔ ∀ (s : Finset J) (ε : ℝ), 0 < ε → ∃ z ∈ S, ∀ j ∈ s, ‖y j - z j‖ < ε := by
  constructor
  · intro h s ε hε
    have h1 : IsOpen (⋂ j ∈ s, {z : J → ℂ | ‖y j - z j‖ < ε}) := isOpen_biInter_finset fun j _ =>
      isOpen_lt (continuous_const.sub (continuous_apply j)).norm continuous_const
    obtain ⟨z, hz, hzS⟩ := mem_closure_iff.1 h _ h1 (Set.mem_iInter₂.2 fun j _ => by
      change ‖y j - y j‖ < ε
      rwa [sub_self, norm_zero])
    exact ⟨z, hzS, fun j hj => Set.mem_iInter₂.1 hz j hj⟩
  · intro h
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨J₀, hJ₀, t, ht, htU⟩ := hU
    have h1 : ∀ j ∈ hJ₀.toFinset, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Metric.ball (y j) ε ⊆ t j := fun j _ => by
      obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 (ht j)
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
      exact (Metric.ball_subset_ball hε.2.le).trans h2
    obtain ⟨ε, hε, hε0⟩ := (((eventually_all_finset _).2 h1).and self_mem_nhdsWithin).exists
    obtain ⟨z, hzS, hz⟩ := h hJ₀.toFinset ε hε0
    refine ⟨z, htU fun j hj => hε j (hJ₀.mem_toFinset.2 hj) ?_, hzS⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm]
    exact hz j (hJ₀.mem_toFinset.2 hj)

/-- `𝒲(T)` is the closure of the polynomials in `T` in the weak operator topology. -/
theorem mem_polyWOT_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T B : H →L[ℂ] H} :
    B ∈ polyWOT T ↔ ContinuousLinearMapWOT.ofCLM B ∈
      closure (Set.range fun q : ℂ[X] => (ContinuousLinearMapWOT.ofCLM (aeval T q) : H →WOT[ℂ] H)) := by
  rw [ContinuousLinearMapWOT.isInducing_inducingFn.closure_eq_preimage_closure_image, Set.mem_preimage,
    mem_closure_pi_iff]
  constructor
  · intro h s ε hε
    obtain ⟨q, hq⟩ := h (s.image fun j => (j.1, (InnerProductSpace.toDual ℂ H).symm j.2)) ε hε
    refine ⟨_, ⟨_, ⟨q, rfl⟩, rfl⟩, fun j hj => ?_⟩
    have h1 := hq _ (Finset.mem_image_of_mem _ hj)
    rw [InnerProductSpace.toDual_symm_apply, _root_.sub_apply, map_sub] at h1
    exact h1
  · intro h s ε hε
    obtain ⟨_, ⟨_, ⟨q, rfl⟩, rfl⟩, hq⟩ := h (s.image fun p => (p.1, InnerProductSpace.toDual ℂ H p.2)) ε hε
    refine ⟨q, fun p hp => ?_⟩
    have h1 := hq _ (Finset.mem_image_of_mem _ hp)
    rw [_root_.sub_apply, inner_sub_right]
    exact h1

end FinInv.CompLat
