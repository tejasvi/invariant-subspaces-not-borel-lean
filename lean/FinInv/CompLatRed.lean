import FinInv.SpecCompLatRed
import FinInv.CompLatMain

/-!
# Idempotents that commute with the operator, and reducing subspaces

`theorem11_red : stmt_theorem11_red` (`FinInv/SpecCompLatRed.lean`): Theorem 1.1 of T. S. Tomar, "Compact lattices of
invariant subspaces", version 3, without the statement on the commutant. The operator is that of
`FinInv/CompLatRun.lean`.

**The argument** (`exists_near_both`, `eq_zero_or_one_of_idem`). Let `E` be a bounded idempotent that commutes with `T`,
`E ≠ 0, 1`. Its range and its kernel are closed and invariant, so they are `H_a` and `H_b` with `a, b ≠ 0`. For large
odd `n` a vector `w ≠ 0` in the block `(⊤, ⊥)` of `E_n` lies in the upper spaces of all `⟨a⟩_t` and `⟨b⟩_t`, because
these elements are not `⊥`, and hence `P_a w` and `P_b w` are close to `w`. This is impossible, since `E P_a w = P_a w`
and `E P_b w = 0`.

The statement on idempotents is not in version 3 of the paper. The paper proves that there are no reducing subspaces
with Proposition 4.6 (f), for which the spaces `E_n` contain an additional summand. The argument here is shorter and
does not use this summand.

* `eq_bot_or_top_of_reducing`: the same argument for a subspace `M` and its orthogonal complement.
* `RealizedR.affine`, `theorem11_red`: the reduction to sets `Σ` in normal position is that of `theorem11`.
* `theorem11_of_red`: `stmt_theorem11_red` implies `stmt_theorem11`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Filter Topology FinInv.Base0 FinInv.Q81 FinInv.ContLat ISP ISP.Base41 Classical

universe u

section Reducing

variable {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] {χ : ℕ → X → ℝ} [hχ : Fact (IsDetermining χ)]
  {Sig : Set ℂ} {ζ : ℕ → ℂ} {R : Run χ Sig ζ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (e : Emt R.tw H)

/-- For `a, b ≠ 0` there is a vector `x ≠ 0` such that `P_a x` and `P_b x` are close to `x`. -/
theorem exists_near_both {a b : X} (ha : ¬ a ≤ ⊥) (hb : ¬ b ≤ ⊥) {ε : ℝ} (hε : 0 < ε) : ∃ x : H, x ≠ 0 ∧
    ‖Pz e a x - x‖ ≤ ε * ‖x‖ ∧ ‖Pz e b x - x‖ ≤ ε * ‖x‖ := by
  have hlam : ∀ᶠ n in atTop, 8 * R.lam n ≤ ε := by
    have h1 := R.tendsto_lam.const_mul 8
    rw [mul_zero] at h1
    exact h1.eventually_le_const hε
  obtain ⟨N, hN⟩ := (((eventually_not_below (R := R) ha).and (eventually_not_below (R := R) hb)).and
    hlam).exists_forall_of_atTop
  obtain ⟨m, hm, hme⟩ : ∃ m ≥ N, Even m := ⟨2 * N, by omega, even_two_mul N⟩
  have hbot : R.pt (m + 1) zeroShift ⊥ = ⊥ := pt_bot hχ.out _
  have hs : sgn (m + 1) = true := decide_eq_true fun h => (Nat.even_add_one.1 h) hme
  obtain ⟨p, hp⟩ : ∃ p : Om (R.lat (m + 1)), p.1.2 = ⊥ := by
    have _ := nontrivial_FL hχ.out (R.st (m + 1)).hk (R.st (m + 1)).hN
    exact ⟨⟨(⊤, ⊥), fun h => bot_ne_top (le_antisymm bot_le h)⟩, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (R.st (m + 1)).lv.v p := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by
    rw [hw]
    exact (R.st (m + 1)).lv.lev.li.ne_zero (p, ⟨0, (R.st (m + 1)).lv.lev.pos⟩)
  have key : ∀ c : X, ¬ Below χ (R.lam m ^ 2) c ⊥ →
      ‖Pz e c (io e (m + 1) w) - io e (m + 1) w‖ ≤ ε * ‖io e (m + 1) w‖ := fun c hc => by
    have h1 : ‖Pz e c (io e (m + 1) w) - io e (m + 1) w‖ ≤ 8 * R.lam (m + 1) * ‖w‖ :=
      Pz_inner e (m + 1) c fun t => selProj_of_mem _ fun q hq => by
        rw [hw, (R.st (m + 1)).lv.lev.pr_v]
        refine ite_eq_right fun h => hq ?_
        rw [← h, hs]
        change ¬ R.pt (m + 1) t c ≤ p.1.2
        rw [hp, ← hbot]
        exact fun h2 => hc ((R.sp m).p5 c ⊥ _ _ h2)
    rw [(io e (m + 1)).norm_map]
    exact h1.trans (mul_le_mul_of_nonneg_right (hN (m + 1) (by omega)).2 (norm_nonneg w))
  exact ⟨io e (m + 1) w, fun h => hw0 ((map_eq_zero_iff _ (io e (m + 1)).injective).1 h), key a (hN m hm).1.1,
    key b (hN m hm).1.2⟩

theorem Hz_eq_bot {c : X} (hc : c ≤ ⊥) : Hz e c = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
  rw [← (mem_Hz e).1 hx, le_bot_iff.1 hc, Pz_bot]

/-- **The bounded idempotents that commute with `T`** are `0` and `1`. -/
theorem eq_zero_or_one_of_idem [CompactSpace X] [OrderClosedTopology X] {A : H →L[ℂ] H} (hA : A * A = A)
    (hAT : A * e.T = e.T * A) : A = 0 ∨ A = 1 := by
  have hA' : ∀ x, A (A x) = A x := fun x => DFunLike.congr_fun hA x
  have hAT' : ∀ x, A (e.T x) = e.T (A x) := fun x => DFunLike.congr_fun hAT x
  -- the range and the kernel
  obtain ⟨a, ha⟩ := exists_eq_Hz e (N := A.toLinearMap.eqLocus LinearMap.id)
    ⟨isClosed_eq A.continuous continuous_id, fun x hx => by
      have h1 : A x = x := hx
      change A (e.T x) = e.T x
      rw [hAT', h1]⟩
  obtain ⟨b, hb⟩ := exists_eq_Hz e (N := A.toLinearMap.eqLocus 0)
    ⟨isClosed_eq A.continuous continuous_const, fun x hx => by
      have h1 : A x = 0 := hx
      change A (e.T x) = 0
      rw [hAT', h1, map_zero]⟩
  have ha' : ∀ x, x ∈ Hz e a ↔ A x = x := fun x => by
    rw [ha]
    rfl
  have hb' : ∀ x, x ∈ Hz e b ↔ A x = 0 := fun x => by
    rw [hb]
    rfl
  by_cases ha0 : a ≤ ⊥
  · refine Or.inl (ContinuousLinearMap.ext fun x => ?_)
    have h1 := (ha' (A x)).2 (hA' x)
    rw [Hz_eq_bot e ha0] at h1
    exact (Submodule.mem_bot ℂ).1 h1
  by_cases hb0 : b ≤ ⊥
  · refine Or.inr (ContinuousLinearMap.ext fun x => ?_)
    have h1 := (hb' (x - A x)).2 (by rw [map_sub, hA', sub_self])
    rw [Hz_eq_bot e hb0] at h1
    exact (sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 h1)).symm
  exfalso
  have hε : 0 < 1 / (4 * (1 + ‖A‖)) := by positivity
  obtain ⟨x, hx0, h1, h2⟩ := exists_near_both e ha0 hb0 hε
  obtain ⟨ε, hεε⟩ : ∃ ε, ε = 1 / (4 * (1 + ‖A‖)) := ⟨_, rfl⟩
  rw [← hεε] at h1 h2 hε
  have h3 : A (Pz e a x) = Pz e a x := (ha' _).1 (Pz_mem e a x)
  have h4 : A (Pz e b x) = 0 := (hb' _).1 (Pz_mem e b x)
  have h5 : Pz e a x = A (Pz e a x - Pz e b x) := by rw [map_sub, h3, h4, sub_zero]
  have h6 : ‖Pz e a x - Pz e b x‖ ≤ 2 * (ε * ‖x‖) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_
    rw [norm_sub_rev x]
    linarith
  have h7 : ‖Pz e a x‖ ≤ ‖A‖ * (2 * (ε * ‖x‖)) := by
    rw [h5]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left h6 (norm_nonneg A))
  have h8 := norm_le_norm_add_norm_sub (Pz e a x) x
  have h9 := norm_pos_iff.2 hx0
  have h10 : ε * (1 + ‖A‖) = 1 / 4 := by
    rw [hεε]
    field_simp
  have h11 : ‖A‖ * (2 * (ε * ‖x‖)) + ε * ‖x‖ ≤ 2 * (ε * (1 + ‖A‖)) * ‖x‖ := by
    have := mul_nonneg hε.le h9.le
    linarith
  rw [h10] at h11
  linarith

/-- **There are no reducing subspaces** except `0` and `H`. -/
theorem eq_bot_or_top_of_reducing [CompactSpace X] [OrderClosedTopology X] {M : Submodule ℂ H} (hM : M ∈ Lat e.T)
    (hM' : Mᗮ ∈ Lat e.T) : M = ⊥ ∨ M = ⊤ := by
  have _ : CompleteSpace M := hM.1.completeSpace_coe
  obtain ⟨a, ha⟩ := exists_eq_Hz e hM
  obtain ⟨b, hb⟩ := exists_eq_Hz e hM'
  by_cases ha0 : a ≤ ⊥
  · exact Or.inl (ha ▸ Hz_eq_bot e ha0)
  by_cases hb0 : b ≤ ⊥
  · exact Or.inr ((Submodule.orthogonal_eq_bot_iff).1 (hb ▸ Hz_eq_bot e hb0))
  exfalso
  obtain ⟨x, hx0, h1, h2⟩ := exists_near_both e ha0 hb0 (show (0 : ℝ) < 1 / 4 by norm_num)
  have h3 : Pz e b (Pz e a x) = 0 := Pz_eq_zero e fun u hu => by
    have h4 : u ∈ Mᗮ := hb ▸ hu
    exact Submodule.inner_left_of_mem_orthogonal (ha ▸ Pz_mem e a x) h4
  have h4 := norm_Pz_le e b (Pz e a x - x)
  rw [map_sub, h3, zero_sub, norm_neg] at h4
  have h5 := norm_le_norm_add_norm_sub (Pz e b x) x
  have h6 := norm_pos_iff.2 hx0
  linarith

end Reducing

/-! ### The theorem -/

/-- The assertion of the theorem for `X` and `Σ`. -/
def RealizedR (X : Type u) [TopologicalSpace X] [PartialOrder X] (Sig : Set ℂ) : Prop :=
  ∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧
    (∃ e : X ≃o ↥(Lat T), @IsHomeomorph X ↥(Lat T) _ (strongLat T) e ∧
      ∀ a b, a < b → ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ)) ∧
    (∀ E : ell2 →L[ℂ] ell2, E * E = E → E * T = T * E → E = 0 ∨ E = 1) ∧
    ∀ M : Submodule ℂ ell2, M ∈ Lat T → Mᗮ ∈ Lat T → M = ⊥ ∨ M = ⊤

/-- The theorem for sets `Σ` in normal position. -/
theorem normalized_red {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] [Nontrivial X]
    (hX : IsCompactOrderedLattice X) {Sig : Set ℂ} (hSk : IsCompact Sig) (hSc : IsConnected Sig) (h0 : (0 : ℂ) ∈ Sig)
    (h8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) (hJ : SmallPoly Sig 0) : RealizedR X Sig := by
  obtain ⟨χ, hχ⟩ := functions X hX
  have _ : Fact (IsDetermining χ) := ⟨hχ⟩
  have _ := hX.compact
  have _ := hX.orderClosed
  obtain ⟨ζ, R, e, hT⟩ := exists_limit (χ := χ) hX hJ hSc hSk.isClosed h0 h8
  exact ⟨e.T, hT, ⟨isoLat e, isHomeomorph_isoLat e, fun a b hab => not_finiteDimensional_Hz e hab⟩,
    fun A hA hAT => eq_zero_or_one_of_idem e hA hAT, fun M hM hM' => eq_bot_or_top_of_reducing e hM hM'⟩

/-- An operator that commutes with `α⁻¹ T + a` commutes with `T`. -/
theorem comm_of_affine {T A : ell2 →L[ℂ] ell2} {α : ℂ} (hα : α ≠ 0) (a : ℂ)
    (h : A * (α⁻¹ • T + a • 1) = (α⁻¹ • T + a • 1) * A) : A * T = T * A := by
  refine ContinuousLinearMap.ext fun x => ?_
  have h1 : A (α⁻¹ • T x + a • x) = α⁻¹ • T (A x) + a • A x := DFunLike.congr_fun h x
  rw [map_add, map_smul, map_smul] at h1
  exact smul_right_injective _ (inv_ne_zero hα) (add_right_cancel h1)

theorem RealizedR.affine {X : Type u} [TopologicalSpace X] [PartialOrder X] {Sig : Set ℂ} {α : ℂ} (hα : α ≠ 0) (a : ℂ)
    (h : RealizedR X ((fun z => α * (z - a)) '' Sig)) : RealizedR X Sig := by
  obtain ⟨T, hT, h1, h2, h3⟩ := h
  have hLat : Lat (α⁻¹ • T + a • 1) = Lat T := Lat_smul_add T (inv_ne_zero hα) a
  refine ⟨α⁻¹ • T + a • 1, ?_, ?_, fun A hA hAT => h2 A hA (comm_of_affine hα a hAT),
    fun M hM hM' => h3 M (hLat ▸ hM) (hLat ▸ hM')⟩
  · ext z
    rw [mem_spectrum_affine T hα a z, hT]
    refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
    rintro ⟨w, hw, hwz⟩
    have h4 : w - a = z - a := mul_left_cancel₀ hα hwz
    rwa [← sub_left_inj.1 h4]
  · rw [strongLat_eq] at h1 ⊢
    rw [hLat]
    exact h1

/-- **Theorem 1.1**, without the statement on the commutant, and a statement on idempotents. -/
theorem theorem11_red : stmt_theorem11_red.{u} := by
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
  refine RealizedR.affine hαc a (normalized_red hX (hSc.image hφ) (hS.image _ hφ.continuousOn)
    ⟨a, ha, by simp⟩ ?_ (smallPoly_image hαc hJ))
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le]
  calc α * ‖z - a‖ ≤ α * (r + 1) := mul_le_mul_of_nonneg_left ((hr' z hz).trans (by linarith)) hα0.le
    _ = 1 / 8 := by rw [hα]; field_simp

/-- The statement contains `stmt_theorem11`. -/
theorem theorem11_of_red (h : stmt_theorem11_red.{u}) : stmt_theorem11.{u} := fun X _ _ _ hX Sig h1 h2 => by
  obtain ⟨T, hT, h3, -⟩ := h X hX Sig h1 h2
  exact ⟨T, hT, h3⟩

end FinInv.CompLat
