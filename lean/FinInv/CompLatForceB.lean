import FinInv.CompLatForceA

/-!
# The forced array

The notation is that of `FinInv/CompLatForceA.lean`. This is Proposition 3.4 of T. S. Tomar, "Compact lattices of
invariant subspaces", version 3, in a weaker form and for a family `𝔉` with the property `Forcing`, and its transfer to
the space `E'` of the step. The paper compares the compression of `B` to `E^A` with an element of the algebra `𝔐`; here
the compression to `E` is compared with an operator that commutes with `S`.

* `HasW ε B`: the compression of `B` to `E` has distance at most `ε` from an operator that commutes with `S`.
* `exists_forced`: there is an array such that every operator `B` with `‖B‖ ≤ 1` that maps the lower space of `a` into
  the upper space of `b` for all `(a, b) ∈ T`, for some `T ∈ 𝔉`, has this property. This follows from `exists_four`
  and `exists_mw`.
* `AppLU 𝔟 ϖ B p q`: the approximate form of this condition. `exists_varpi`: it is sufficient for a small `ϖ > 0`, by
  compactness; `𝔉` is finite.
* `jJ`: the isometry `2^{-1/2} (j_1 + j_2)` of `Y` into `E'`. `gl_forced`: the property for operators on `E'`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 FinInv.ContLat ISP.Base41 Classical Filter Topology

section Forced

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] [Nonempty A] {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ}
  {h : IsLevel S v d} {z : D →L[ℂ] D} {φ : A → P' →o P} {s : Bool} {ϱ : ℝ}

/-- The compression of `B` to `E` is almost an operator that commutes with `S`. -/
def HasW (S : E →L[ℂ] E) {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (i : E → Y) (ε : ℝ) (B : Y →L[ℂ] Y) :
    Prop :=
  ∃ W : E →L[ℂ] E, W * S = S * W ∧ ∀ x y : E, ‖inner ℂ (i y) (B (i x)) - inner ℂ y (W x)‖ ≤ ε * ‖x‖ * ‖y‖

/-- **The forced array.** -/
theorem exists_forced [Nontrivial P'] {u : Unit → D} (hz : IsLevel z u d) (hb : ∀ α, φ α ⊥ = ⊥) (ht : ∀ α, φ α ⊤ = ⊤)
    (hϱ : 0 < ϱ) {I J : ℕ → Set P'} {𝔉 : Set (Set (P' × P'))} (hF : Forcing φ I J 𝔉) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝔟 : Arr h z φ s ϱ, ∀ T ∈ 𝔉, ∀ B : YSp A E 𝔟.K₀ D →L[ℂ] YSp A E 𝔟.K₀ D, ‖B‖ ≤ 1 →
      (∀ p ∈ T, MapsLU 𝔟 B p.1 p.2) → HasW S (ib A 𝔟.K₀ D) ε B := by
  obtain ⟨𝔞, h1, h2⟩ := exists_arr_lab (φ := φ) (s := s) h hz hb ht hϱ
  rcases isEmpty_or_nonempty 𝔞.K with hK | hK
  · refine ⟨𝔞, fun T _ B _ _ => ⟨0, by rw [zero_mul, mul_zero], fun x y => ?_⟩⟩
    have h3 : ∀ w : YSp A E 𝔞.K₀ D, w = 0 := fun w => by
      rw [← 𝔞.Φ.apply_symm_apply w, show 𝔞.Φ.symm w = 0 from piLp_ext fun k => (hK.false k).elim, map_zero]
    rw [h3 (ib A 𝔞.K₀ D y), inner_zero_left, _root_.zero_apply, inner_zero_right, sub_zero, norm_zero]
    positivity
  · obtain ⟨δ, hδ, h3⟩ := exists_mw (A := A) h hz 𝔞.K₀ hε
    obtain ⟨𝔟, U, h4, h5⟩ := exists_four hz 𝔞 hK (fun k => hF.row _ (h1 k)) (fun k => hF.col _ (h2 k)) hF.top hF.bot
      hF.mono_row hF.mono_col hF.nonempty hF.pair hδ
    refine ⟨𝔟, fun T hT B hB hmaps => ?_⟩
    obtain ⟨W, hW, h6⟩ := h3 (cpU U B) (norm_cpU_le U hB) (h5 T hT B hB hmaps)
    refine ⟨W, hW, fun x y => ?_⟩
    have h7 := h6 x y
    rw [cpU_apply, inner_iadj] at h7
    have h8 : ∀ x : E, U (ib A (𝔞.K₀ ⊕ (A × Om P)) D x) = ib A 𝔟.K₀ D x := fun x => h4.base _
    rwa [h8, h8] at h7

/-! ### The approximate condition -/

/-- The operator `B` almost maps the lower space of `p` into the upper space of `q`. -/
def AppLU (𝔟 : Arr h z φ s ϱ) (ϖ : ℝ) (B : YSp A E 𝔟.K₀ D →L[ℂ] YSp A E 𝔟.K₀ D) (p q : P') : Prop :=
  ∀ x : PiLp 2 fun _ : 𝔟.K => D, (∀ k, ¬ 𝔟.row k ≤ p → x k = 0) → ∀ y,
    (∀ x' : PiLp 2 fun _ : 𝔟.K => D, (∀ k, q ≤ 𝔟.col k → x' k = 0) → inner ℂ y (𝔟.Φ x') = 0) →
      ‖inner ℂ y (B (𝔟.Φ x))‖ ≤ ϖ * ‖𝔟.Φ x‖ * ‖y‖

/-- The exact condition follows from the approximate one with `ϖ = 0`. -/
theorem mapsLU_of_app (𝔟 : Arr h z φ s ϱ) {B : YSp A E 𝔟.K₀ D →L[ℂ] YSp A E 𝔟.K₀ D} {p q : P'}
    (hB : AppLU 𝔟 0 B p q) : MapsLU 𝔟 B p q := by
  intro x hx
  let N : Submodule ℂ (YSp A E 𝔟.K₀ D) :=
    { carrier := {w | ∀ k, q ≤ 𝔟.col k → 𝔟.Φ.symm w k = 0}
      add_mem' := fun {w w'} hw hw' k hk => by
        rw [map_add]
        exact (congrArg₂ (· + ·) (hw k hk) (hw' k hk)).trans (add_zero 0)
      zero_mem' := fun k _ => by
        rw [map_zero]
        rfl
      smul_mem' := fun c w hw k hk => by
        rw [map_smul]
        exact (congrArg (c • ·) (hw k hk)).trans (smul_zero c) }
  have h1 : B (𝔟.Φ x) ∈ Nᗮᗮ := by
    refine (Submodule.mem_orthogonal Nᗮ _).2 fun y hy => ?_
    have h2 := hB x hx y fun x' hx' => by
      refine (Submodule.mem_orthogonal' N y).1 hy _ fun k hk => ?_
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact hx' k hk
    rw [zero_mul, zero_mul] at h2
    exact (norm_le_zero_iff (a := (inner ℂ y (B (𝔟.Φ x)) : ℂ))).1 h2
  rw [Submodule.orthogonal_orthogonal] at h1
  exact h1

/-- One set `T`. -/
theorem exists_varpi_one (𝔟 : Arr h z φ s ϱ) {T : Set (P' × P')} {ε : ℝ} (hε : 0 < ε)
    (hT : ∀ B : YSp A E 𝔟.K₀ D →L[ℂ] YSp A E 𝔟.K₀ D, ‖B‖ ≤ 1 → (∀ p ∈ T, MapsLU 𝔟 B p.1 p.2) →
      HasW S (ib A 𝔟.K₀ D) (ε / 2) B) : ∃ ϖ : ℝ, 0 < ϖ ∧ ∀ B : YSp A E 𝔟.K₀ D →L[ℂ] YSp A E 𝔟.K₀ D, ‖B‖ ≤ 1 →
        (∀ p ∈ T, AppLU 𝔟 ϖ B p.1 p.2) → HasW S (ib A 𝔟.K₀ D) ε B := by
  by_contra hcon
  push Not at hcon
  choose B hB hB4 hW using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  have _ : ProperSpace (YSp A E 𝔟.K₀ D →L[ℂ] YSp A E 𝔟.K₀ D) := FiniteDimensional.proper ℂ _
  obtain ⟨B₁, hB₁, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : YSp A E 𝔟.K₀ D →L[ℂ] YSp A E 𝔟.K₀ D) 1).tendsto_subseq
    (x := B) fun k => mem_closedBall_zero_iff.2 (hB k)
  have h0 : Tendsto (fun k => 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop
  have hev : ∀ y, Tendsto (fun k => B (ψ k) y) atTop (𝓝 (B₁ y)) := fun y =>
    ((ContinuousLinearMap.apply ℂ _ y).continuous.tendsto B₁).comp hlim
  obtain ⟨W, hW1, hW2⟩ := hT B₁ (mem_closedBall_zero_iff.1 hB₁) fun p hp => mapsLU_of_app 𝔟 fun x hx y hy => by
    have h1 : Tendsto (fun k => 1 / ((ψ k : ℝ) + 1) * ‖𝔟.Φ x‖ * ‖y‖) atTop (𝓝 (0 * ‖𝔟.Φ x‖ * ‖y‖)) :=
      (h0.mul_const _).mul_const _
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.inner (hev (𝔟.Φ x))).norm h1 fun k =>
      hB4 (ψ k) p hp x hx y hy
  obtain ⟨k, hk⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually_le_const (half_pos hε)).exists
  refine hW (ψ k) ⟨W, hW1, fun x y => ?_⟩
  have h1 : inner ℂ (ib A 𝔟.K₀ D y) (B (ψ k) (ib A 𝔟.K₀ D x)) - inner ℂ y (W x) =
      inner ℂ (ib A 𝔟.K₀ D y) (((B ∘ ψ) k - B₁) (ib A 𝔟.K₀ D x)) +
        (inner ℂ (ib A 𝔟.K₀ D y) (B₁ (ib A 𝔟.K₀ D x)) - inner ℂ y (W x)) := by
    rw [_root_.sub_apply, inner_sub_right]
    exact (sub_add_sub_cancel _ _ _).symm
  have h2 := ((B ∘ ψ) k - B₁).le_of_opNorm_le hk (ib A 𝔟.K₀ D x)
  have h3 := (norm_inner_le_norm (𝕜 := ℂ) (ib A 𝔟.K₀ D y) (((B ∘ ψ) k - B₁) (ib A 𝔟.K₀ D x))).trans
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  rw [norm_ib, norm_ib] at h3
  rw [h1]
  refine (norm_add_le _ _).trans ((add_le_add h3 (hW2 x y)).trans (le_of_eq ?_))
  ring

theorem AppLU.mono {𝔟 : Arr h z φ s ϱ} {ϖ ϖ' : ℝ} (hϖ : ϖ ≤ ϖ') {B : YSp A E 𝔟.K₀ D →L[ℂ] YSp A E 𝔟.K₀ D} {p q : P'}
    (hB : AppLU 𝔟 ϖ B p q) : AppLU 𝔟 ϖ' B p q := fun x hx y hy =>
  (hB x hx y hy).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hϖ (norm_nonneg _)) (norm_nonneg _))

/-- **One number for all sets** `T ∈ 𝔉`. -/
theorem exists_varpi (𝔟 : Arr h z φ s ϱ) {𝔉 : Set (Set (P' × P'))} {ε : ℝ} (hε : 0 < ε)
    (hT : ∀ T ∈ 𝔉, ∀ B : YSp A E 𝔟.K₀ D →L[ℂ] YSp A E 𝔟.K₀ D, ‖B‖ ≤ 1 → (∀ p ∈ T, MapsLU 𝔟 B p.1 p.2) →
      HasW S (ib A 𝔟.K₀ D) (ε / 2) B) : ∃ ϖ : ℝ, 0 < ϖ ∧ ∀ T ∈ 𝔉, ∀ B : YSp A E 𝔟.K₀ D →L[ℂ] YSp A E 𝔟.K₀ D, ‖B‖ ≤ 1 →
        (∀ p ∈ T, AppLU 𝔟 ϖ B p.1 p.2) → HasW S (ib A 𝔟.K₀ D) ε B := by
  have h𝔉 : 𝔉.Finite := Set.toFinite 𝔉
  have h1 : ∀ T ∈ 𝔉, ∀ᶠ ϖ in 𝓝[>] (0 : ℝ), ∀ B : YSp A E 𝔟.K₀ D →L[ℂ] YSp A E 𝔟.K₀ D, ‖B‖ ≤ 1 →
      (∀ p ∈ T, AppLU 𝔟 ϖ B p.1 p.2) → HasW S (ib A 𝔟.K₀ D) ε B := fun T hT' => by
    obtain ⟨ϖ, hϖ, h2⟩ := exists_varpi_one 𝔟 hε (hT T hT')
    filter_upwards [Ioo_mem_nhdsGT hϖ] with ϖ' hϖ' B hB h3
    exact h2 B hB fun p hp => (h3 p hp).mono hϖ'.2.le
  obtain ⟨ϖ, h2, h3⟩ := (((Filter.eventually_all_finite h𝔉).2 h1).and self_mem_nhdsWithin).exists
  exact ⟨ϖ, h3, h2⟩

end Forced

/-! ### From `E'` to the array -/

section Glued

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] [Nonempty A] {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ} {h : IsLevel S v d}
  {z : D →L[ℂ] D} {φ : A → P' →o P} {s : Bool} {ϱ : ℝ} (a : Arr h z φ s ϱ)
  {e : Bool → (PiLp 2 fun _ : a.K => D) →ₗᵢ[ℂ] F} {lam : Bool → ℝ} (hlam : ∀ σ, lam σ ≠ 0)
  (horth : ∀ x y, inner ℂ (e false x) (e true y) = 0) {W : F →L[ℂ] F} {w : Unit → F} {m : ℕ} (hW : IsLevel W w m)
  (hn : ‖lft a.row a.col a.Φ e hlam W‖ < 1)

/-- The isometry `2^{-1/2} (j_1 + j_2)`. -/
noncomputable def jJ : YSp A E a.K₀ D →ₗᵢ[ℂ] GSp a.row a.col a.Φ e lam where
  toFun y := ((√2 : ℝ) : ℂ)⁻¹ • ∑ σ, jj a.Φ hlam horth a.not_le σ y
  map_add' x y := by simp only [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    rw [← Finset.smul_sum, smul_comm]
  norm_map' y := by
    change ‖((√2 : ℝ) : ℂ)⁻¹ • ∑ σ, jj a.Φ hlam horth a.not_le σ y‖ = ‖y‖
    rw [norm_smul, norm_sum_jj, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 two_pos), one_mul]

theorem jJ_apply (y : YSp A E a.K₀ D) :
    jJ a hlam horth y = ((√2 : ℝ) : ℂ)⁻¹ • ∑ σ, jj a.Φ hlam horth a.not_le σ y := rfl

/-- The vector `ι x` of `E'`. -/
theorem jJ_ib (x : E) : jJ a hlam horth (ib A a.K₀ D x) = VV a.Φ hlam horth a.not_le (cp fun _ => x) := by
  rw [VV_cp a hlam horth fun _ => x]
  have h1 : (WithLp.toLp 2 (ca (A := A) fun _ => x, 0) : YSp A E a.K₀ D) = ((√2 : ℝ) : ℂ)⁻¹ • ib A a.K₀ D x := by
    refine congrArg (WithLp.toLp 2) (Prod.ext (piLp_ext fun α => ?_) (smul_zero _).symm)
    change (((√(Fintype.card (Bool × A)) : ℝ) : ℂ)⁻¹) • x = ((√2 : ℝ) : ℂ)⁻¹ • (((√(Fintype.card A) : ℝ) : ℂ)⁻¹) • x
    rw [smul_smul, ← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num), Fintype.card_prod, Fintype.card_bool]
    push_cast
    rfl
  rw [h1, jJ_apply]
  simp only [map_smul]
  rw [Finset.smul_sum]

/-- **The property for operators on `E'`.** -/
theorem gl_forced {T : Set (P' × P')} {ϖ ε : ℝ} (hT : ∀ B : YSp A E a.K₀ D →L[ℂ] YSp A E a.K₀ D, ‖B‖ ≤ 1 →
      (∀ p ∈ T, AppLU a ϖ B p.1 p.2) → HasW S (ib A a.K₀ D) ε B)
    (B : GSp a.row a.col a.Φ e lam →L[ℂ] GSp a.row a.col a.Φ e lam) (hB : ‖B‖ ≤ 1)
    (hBT : ∀ p ∈ T, ∀ x ∈ bl (lft_level a.Φ hlam hW hn) (Sel false p.1), ∀ y,
      (∀ g ∈ bl (lft_level a.Φ hlam hW hn) (Sel true p.2), inner ℂ y g = 0) → ‖inner ℂ y (B x)‖ ≤ ϖ * ‖x‖ * ‖y‖) :
    HasW S (fun x => VV a.Φ hlam horth a.not_le (cp fun _ => x)) ε B := by
  obtain ⟨W', h1, h2⟩ := hT (cpU (jJ a hlam horth) B) (norm_cpU_le _ hB) fun p hp x hx y hy => by
    rw [cpU_apply, inner_iadj]
    have h3 := hBT p hp (jJ a hlam horth (a.Φ x)) ?_ (jJ a hlam horth y) ?_
    · rwa [(jJ a hlam horth).norm_map, (jJ a hlam horth).norm_map] at h3
    · rw [jJ_apply]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => jj_mem_lower a.Φ hlam horth a.not_le hW hn σ hx)
    · intro g hg
      rw [jJ_apply, inner_smul_left, sum_inner, Finset.sum_eq_zero, mul_zero]
      exact fun σ _ => inner_jj_upper a.Φ hlam horth a.not_le hW hn σ hy hg
  refine ⟨W', h1, fun x y => ?_⟩
  have h3 := h2 x y
  rwa [cpU_apply, inner_iadj, jJ_ib, jJ_ib] at h3

end Glued

end FinInv.CompLat
