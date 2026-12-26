import FinInv.CompLatExcl
import FinInv.CompLatTop
import FinInv.ContLatATop
import FinInv.Base0Main
import FinInv.Q81Main

/-!
# Compact lattices of invariant subspaces

`theorem11 : stmt_theorem11` (`FinInv/SpecCompLat.lean`): this is Theorem 1.1 of T. S. Tomar, "Compact lattices of
invariant subspaces", version 3, without its last sentence (for the full theorem see `FinInv/CompLatFull.lean`). For the
known cases and the sources see `FinInv/SpecCompLat.lean` and `FinInv/SpecCompLatStep.lean`.

* `exists_least`, `exists_greatest`: a nonempty closed subset of a compact ordered lattice that contains `a ⊓ b`
  (`a ⊔ b`) with `a` and `b` has a least (greatest) element. This replaces the convergence of monotone nets in the
  paper.
* `exists_eq_Hz`: every closed invariant subspace `N` is a space `H_b`. For `v ∈ N` let `a(v)` be the least `c` with
  `v ∈ H_c`. Proposition 7.1, for `v` and the vectors orthogonal to `N`, gives `H_{a(v)} ⊆ N`. Let `b` be the greatest
  `c` with `H_c ⊆ N`. Then `a(v) ≤ b` for all `v ∈ N`.
* `isoLat`, `isHomeomorph_isoLat`: the isomorphism `z ↦ H_z` of `X` onto `Lat T`. It is a continuous bijection of a
  compact space onto a Hausdorff space.
* `normalized`: the case `0 ∈ Σ ⊆ {|z| ≤ 1/8}`, if polynomials that vanish at `0` can be made small on `Σ`.
* `RealizedC.affine`, `theorem11`: the reduction to this case. The operators `T` and `α⁻¹ T + a` have the same invariant
  subspaces. For `a` one takes a point of `Σ` with the largest distance from a suitable point.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Filter Topology FinInv.Base0 FinInv.Q81 FinInv.ContLat ISP ISP.Base41 Classical Polynomial

universe u

/-! ### Least and greatest elements -/

section Least

variable {X : Type u} [TopologicalSpace X] [Lattice X] [CompactSpace X] [OrderClosedTopology X] {S : Set X}

theorem exists_least (hS : IsClosed S) (hS0 : S.Nonempty) (hinf : ∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S) :
    ∃ a ∈ S, ∀ c ∈ S, a ≤ c := by
  have _ : Nonempty S := hS0.to_subtype
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun c : S => S ∩ Set.Iic (c : X))
    (fun a b => ⟨⟨a ⊓ b, hinf a a.2 b b.2⟩, fun x hx => ⟨hx.1, le_trans hx.2 inf_le_left⟩,
      fun x hx => ⟨hx.1, le_trans hx.2 inf_le_right⟩⟩)
    (fun c => ⟨c, c.2, le_rfl⟩) (fun c => (hS.inter isClosed_Iic).isCompact) fun c => hS.inter isClosed_Iic
  rw [Set.mem_iInter] at ha
  exact ⟨a, (ha ⟨_, hS0.some_mem⟩).1, fun c hc => (ha ⟨c, hc⟩).2⟩

theorem exists_greatest (hS : IsClosed S) (hS0 : S.Nonempty) (hsup : ∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S) :
    ∃ a ∈ S, ∀ c ∈ S, c ≤ a := by
  have _ : Nonempty S := hS0.to_subtype
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun c : S => S ∩ Set.Ici (c : X))
    (fun a b => ⟨⟨a ⊔ b, hsup a a.2 b b.2⟩, fun x hx => ⟨hx.1, le_trans le_sup_left hx.2⟩,
      fun x hx => ⟨hx.1, le_trans le_sup_right hx.2⟩⟩)
    (fun c => ⟨c, c.2, le_rfl⟩) (fun c => (hS.inter isClosed_Ici).isCompact) fun c => hS.inter isClosed_Ici
  rw [Set.mem_iInter] at ha
  exact ⟨a, (ha ⟨_, hS0.some_mem⟩).1, fun c hc => (ha ⟨c, hc⟩).2⟩

end Least

theorem aeval_mem_of_Lat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : H →L[ℂ] H} {N : Submodule ℂ H}
    (hN : N ∈ Lat T) {v : H} (hv : v ∈ N) (q : ℂ[X]) : aeval T q v ∈ N := by
  have h1 : ∀ k : ℕ, (T ^ k) v ∈ N := fun k => by
    induction k with
    | zero => exact hv
    | succ k ih =>
      rw [pow_succ']
      exact hN.2 _ ih
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact N.add_mem hp hq
  | monomial k c =>
    rw [aeval_monomial, ← Algebra.smul_def]
    exact N.smul_mem c (h1 k)

/-! ### The lattice of the invariant subspaces -/

section Main

variable {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] {χ : ℕ → X → ℝ} [hχ : Fact (IsDetermining χ)]
  {Sig : Set ℂ} {ζ : ℕ → ℂ} {R : Run χ Sig ζ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (e : Emt R.tw H)

/-- A vector that is orthogonal to all vectors orthogonal to a closed subspace belongs to it. -/
theorem mem_of_inner {N : Submodule ℂ H} (hN : IsClosed (N : Set H)) {x : H}
    (h : ∀ w, (∀ u ∈ N, inner ℂ u w = 0) → inner ℂ x w = 0) : x ∈ N := by
  have _ : CompleteSpace N := hN.completeSpace_coe
  rw [← N.orthogonal_orthogonal]
  exact (Submodule.mem_orthogonal' _ _).2 fun w hw => h w ((Submodule.mem_orthogonal _ _).1 hw)

theorem exists_eq_Hz [CompactSpace X] [OrderClosedTopology X] {N : Submodule ℂ H} (hN : N ∈ Lat e.T) :
    ∃ b, Hz e b = N := by
  have h1 : ∀ v ∈ N, ∃ a, v ∈ Hz e a ∧ Hz e a ≤ N := fun v hv => by
    obtain ⟨a, ha, hmin⟩ := exists_least (S := {c | Pz e c v = v}) (isClosed_eq (continuous_Pz e v) continuous_const)
      ⟨⊤, Pz_top e v⟩ fun a ha b hb => mem_Hz_inf e ha hb
    refine ⟨a, ha, fun x hx => mem_of_inner hN.1 fun w hw => ?_⟩
    obtain ⟨c, hc, hcw⟩ := exists_pair e (v := v) (w := w) fun q => by
      rw [← inner_conj_symm, hw _ (aeval_mem_of_Lat hN hv q), map_zero]
    exact inner_of_mem e (Hz_mono e (hmin c hc) hx) hcw
  obtain ⟨b, hb, hmax⟩ := exists_greatest (S := {c | ∀ x, Pz e c x ∈ N}) (by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => hN.1.preimage (continuous_Pz e x))
    ⟨⊥, fun x => by
      rw [Pz_bot]
      exact N.zero_mem⟩ fun a ha b hb x => mem_of_inner hN.1 fun w hw => by
      refine inner_of_mem e (Pz_mem e _ x) (Pz_sup e ?_ ?_)
      · exact Pz_eq_zero e fun u hu => hw u ((mem_Hz e).1 hu ▸ ha u)
      · exact Pz_eq_zero e fun u hu => hw u ((mem_Hz e).1 hu ▸ hb u)
  refine ⟨b, le_antisymm (fun x hx => (mem_Hz e).1 hx ▸ hb x) fun v hv => ?_⟩
  obtain ⟨a, ha, haN⟩ := h1 v hv
  exact Hz_mono e (hmax a fun x => haN (Pz_mem e a x)) ha

variable [CompactSpace X] [OrderClosedTopology X]

/-- **The isomorphism** `z ↦ H_z`. -/
noncomputable def isoLat : X ≃o ↥(Lat e.T) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun z => (⟨Hz e z, Hz_mem_Lat e z⟩ : ↥(Lat e.T)))
    fun _ _ => ⟨le_of_Hz_le e, Hz_mono e⟩) fun N => by
      obtain ⟨b, hb⟩ := exists_eq_Hz e N.2
      exact ⟨b, Subtype.ext hb⟩

theorem coe_isoLat (z : X) : (isoLat e z : Submodule ℂ H) = Hz e z := rfl

theorem latProj_isoLat (z : X) (x : H) : latProj (isoLat e z) x = Pz e z x := by
  have _ : CompleteSpace (Hz e z) := (isClosed_Hz e z).completeSpace_coe
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := Hz e z) (Pz_mem e z x) fun w hw => ?_
  rw [inner_sub_left, inner_Pz, (mem_Hz e).1 hw, sub_self]

theorem isHomeomorph_isoLat : @IsHomeomorph X ↥(Lat e.T) _ (strongLat e.T) (isoLat e) := by
  let _ := strongLat e.T
  have _ : T2Space ↥(Lat e.T) := by
    have h1 := t2_wijsman (𝒩 := Lat e.T) fun N hN => hN.1
    have h2 : strongLat e.T = wijsman (Lat e.T) := strongLat_eq H e.T
    change @T2Space _ (strongLat e.T)
    rw [h2]
    exact h1
  refine isHomeomorph_iff_continuous_bijective.2 ⟨continuous_induced_rng.2 (continuous_pi fun x => ?_),
    (isoLat e).bijective⟩
  exact (continuous_Pz e x).congr fun z => (latProj_isoLat e z x).symm

end Main

/-! ### The theorem -/

/-- The assertion of Theorem 1.1, without its last sentence, for `X` and `Σ`. -/
def RealizedC (X : Type u) [TopologicalSpace X] [PartialOrder X] (Sig : Set ℂ) : Prop :=
  ∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧ ∃ e : X ≃o ↥(Lat T), @IsHomeomorph X ↥(Lat T) _ (strongLat T) e ∧
    ∀ a b, a < b → ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ)

/-- The theorem for sets `Σ` in normal position. -/
theorem normalized {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] [Nontrivial X]
    (hX : IsCompactOrderedLattice X) {Sig : Set ℂ} (hSk : IsCompact Sig) (hSc : IsConnected Sig) (h0 : (0 : ℂ) ∈ Sig)
    (h8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) (hJ : SmallPoly Sig 0) : RealizedC X Sig := by
  obtain ⟨χ, hχ⟩ := functions X hX
  have _ : Fact (IsDetermining χ) := ⟨hχ⟩
  have _ := hX.compact
  have _ := hX.orderClosed
  obtain ⟨ζ, R, e, hT⟩ := exists_limit (χ := χ) hX hJ hSc hSk.isClosed h0 h8
  exact ⟨e.T, hT, isoLat e, isHomeomorph_isoLat e, fun a b hab => not_finiteDimensional_Hz e hab⟩

theorem RealizedC.affine {X : Type u} [TopologicalSpace X] [PartialOrder X] {Sig : Set ℂ} {α : ℂ} (hα : α ≠ 0) (a : ℂ)
    (h : RealizedC X ((fun z => α * (z - a)) '' Sig)) : RealizedC X Sig := by
  obtain ⟨T, hT, h1⟩ := h
  have hLat : Lat (α⁻¹ • T + a • 1) = Lat T := Lat_smul_add T (inv_ne_zero hα) a
  refine ⟨α⁻¹ • T + a • 1, ?_, ?_⟩
  · ext z
    rw [mem_spectrum_affine T hα a z, hT]
    refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
    rintro ⟨w, hw, hwz⟩
    have h4 : w - a = z - a := mul_left_cancel₀ hα hwz
    rwa [← sub_left_inj.1 h4]
  · rw [strongLat_eq] at h1 ⊢
    rw [hLat]
    exact h1

/-- **Theorem 1.1**, without the statements on the commutant and on reducing subspaces. -/
theorem theorem11 : stmt_theorem11.{u} := by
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
  letI := hX.lattice
  letI := hX.boundedOrder
  refine RealizedC.affine hαc a (normalized hX (hSc.image hφ) (hS.image _ hφ.continuousOn)
    ⟨a, ha, by simp⟩ ?_ (smallPoly_image hαc hJ))
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le]
  calc α * ‖z - a‖ ≤ α * (r + 1) := mul_le_mul_of_nonneg_left ((hr' z hz).trans (by linarith)) hα0.le
    _ = 1 / 8 := by rw [hα]; field_simp

end FinInv.CompLat
