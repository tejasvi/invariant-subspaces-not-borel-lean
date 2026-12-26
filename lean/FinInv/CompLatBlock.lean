import FinInv.CompLatGlue

/-!
# A block that is seen from both sides

The notation is that of `FinInv/CompLatGlue.lean`. `exists_block` is the main step in the proof of part (d) of
Proposition 4.6 of T. S. Tomar, "Compact lattices of invariant subspaces", version 3. Let `x = gl f` and `y = gl g` be
vectors of `E'` with norm at most `M`, and suppose that for no `a ∈ P'` both `jj* x` is close to the lower space of
`a` and `jj* y` is close to the orthogonal complement of the upper space of `a`. If `λ_false` is large and `λ_true` is
small, then there is a block `p = (i, k)` such that `u false f p ≠ 0`, and `y` is not orthogonal to some vector
`e true z` in this block.

Proof. Let `I` be the set of the rows `i` for which `R_i (cc (u false f))` is not small, and `J` the set of the
columns `k` such that the inner product of `jj* y` and `Φ (C_k z)` is not small for some `z` with `‖z‖ ≤ 1`. If
`i ≤ k` for all `i ∈ I` and `k ∈ J`, then `a = sup I` contradicts the assumption. If `i ≰ k`, let `p = (i, k)`. The
norm of `E'` shows that `u false f p` is close to `R_i (cc (u false f))`, because `λ_false` is large, and that the
vector `z` in the block `p` is close to `jj (Φ (C_k z))`, because `λ_true` is small.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Q81 ISP.Base41 Classical

section Block

variable {P' : Type} [Lattice P'] [BoundedOrder P'] [Fintype P'] {K D Y F : Type} [Fintype K] [NormedAddCommGroup D]
  [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [FiniteDimensional ℂ Y] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {row col : K → P'} (Φ : (PiLp 2 fun _ : K => D) ≃L[ℂ] Y) {e : Bool → (PiLp 2 fun _ : K => D) →ₗᵢ[ℂ] F}
  {lam : Bool → ℝ}

/-- The vector with the component `x` at `p` and `0` elsewhere. -/
noncomputable def sg {V : Type} [NormedAddCommGroup V] (p : Om P') (x : V) : PiLp 2 fun _ : Om P' => V :=
  WithLp.toLp 2 (Pi.single p x)

theorem sg_self {V : Type} [NormedAddCommGroup V] (p : Om P') (x : V) : sg p x p = x := Pi.single_eq_same _ _

theorem sg_ne {V : Type} [NormedAddCommGroup V] {p q : Om P'} (h : q ≠ p) (x : V) : sg p x q = 0 :=
  Pi.single_eq_of_ne h _

theorem norm_sg {V : Type} [NormedAddCommGroup V] (p : Om P') (x : V) : ‖sg p x‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single p]
  · rw [sg_self]
  · intro q _ hq
    rw [sg_ne hq, norm_zero, zero_pow two_ne_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem cc_sg (p : Om P') (x : PiLp 2 fun _ : K => D) : cc col (sg p x) = msk (fun k => col k = p.1.2) x := by
  rw [cc_apply, Finset.sum_eq_single p]
  · rw [sg_self]
  · intro q _ hq
    rw [sg_ne hq, map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem ee_sg (σ : Bool) (p : Om P') (x : PiLp 2 fun _ : K => D) : ee e σ (sg p x) = sg p (e σ x) := by
  refine piLp_ext fun q => ?_
  change e σ (sg p x q) = _
  by_cases hq : q = p
  · rw [hq, sg_self, sg_self]
  · rw [sg_ne hq, sg_ne hq, map_zero]

theorem norm_rr_le (x : PiLp 2 fun _ : K => D) : ‖rr row x‖ ≤ Fintype.card (Om P') * ‖x‖ := by
  refine (norm_piLp_le _).trans ((Finset.sum_le_sum fun p _ => norm_msk_le _ x).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable (hlam : ∀ σ, lam σ ≠ 0) (horth : ∀ x y, inner ℂ (e false x) (e true y) = 0)

include hlam in
/-- `u false f p` is close to `R_{p.1} (cc (u false f))`. -/
theorem uu_ne_zero {κ M : ℝ} {f : GB P' F} (hf : ‖gl row col Φ e hlam f‖ ≤ M) (hM : M < κ * |lam false|) {p : Om P'}
    (h : κ < ‖msk (fun k => row k = p.1.1) (cc col (uu e false f))‖) : uu e false f p ≠ 0 := by
  intro h1
  have h2 := (norm_ww_le Φ hlam false f).trans hf
  have h3 : ‖ww row col e false f p‖ ≤ ‖ww row col e false f‖ := PiLp.norm_apply_le _ p
  have h4 : ww row col e false f p = uu e false f p - msk (fun k => row k = p.1.1) (cc col (uu e false f)) := rfl
  rw [h4, h1, zero_sub, norm_neg] at h3
  have h5 : 0 < |lam false| := abs_pos.2 (hlam false)
  have h6 : κ * |lam false| < |lam false| * ‖ww row col e false f‖ := by nlinarith
  linarith

include horth in
/-- The vector `z` in the block `p` is close to `jj (Φ (C_{p.2} z))`. -/
theorem inner_block_ne_zero {κ M : ℝ} {g : GB P' F} (hg : ‖gl row col Φ e hlam g‖ ≤ M)
    (hM : |lam true| * (1 + Fintype.card (Om P')) * M < κ) {p : Om P'} {z : PiLp 2 fun _ : K => D} (hz : ‖z‖ ≤ 1)
    (h : κ < ‖(inner ℂ (Φ (msk (fun k => col k = p.1.2) z)) (Φ (cc col (uu e true g))) : ℂ)‖) :
    inner ℂ (gl row col Φ e hlam (sg p (e true z))) (gl row col Φ e hlam g) ≠ 0 := by
  rw [← ee_sg, inner_gl_ee Φ hlam horth, cc_sg]
  intro h1
  have h2 := (norm_ww_le Φ hlam true g).trans hg
  set w := sg p z - rr row (msk (fun k => col k = p.1.2) z) with hw
  have h3 : ‖w‖ ≤ 1 + Fintype.card (Om P') := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_sg]
      exact hz
    · refine (norm_rr_le _).trans ?_
      have h4 := (norm_msk_le (fun k => col k = p.1.2) z).trans hz
      have h5 : (0 : ℝ) ≤ Fintype.card (Om P') := Nat.cast_nonneg _
      nlinarith
  have h4 : ‖(lam true : ℂ) * (lam true * inner ℂ w (ww row col e true g))‖ ≤
      |lam true| * (1 + Fintype.card (Om P')) * M := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h5 := norm_inner_le_norm (𝕜 := ℂ) w (ww row col e true g)
    have h6 : (0 : ℝ) ≤ 1 + Fintype.card (Om P') := by positivity
    calc |lam true| * (|lam true| * ‖(inner ℂ w (ww row col e true g) : ℂ)‖)
        ≤ |lam true| * (|lam true| * (‖w‖ * ‖ww row col e true g‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (abs_nonneg _)) (abs_nonneg _)
      _ = |lam true| * (‖w‖ * (|lam true| * ‖ww row col e true g‖)) := by ring
      _ ≤ |lam true| * ((1 + Fintype.card (Om P')) * M) := mul_le_mul_of_nonneg_left
          (mul_le_mul h3 h2 (by positivity) h6) (abs_nonneg _)
      _ = _ := by ring
  rw [eq_neg_of_add_eq_zero_left h1, norm_neg] at h
  linarith

theorem sum_norm_le_card {ι V : Type} [Fintype ι] [NormedAddCommGroup V] {f : ι → V} {c : ℝ} (h : ∀ i, ‖f i‖ ≤ c) :
    ‖∑ i, f i‖ ≤ Fintype.card ι * c := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A vector is close to the lower space of `a` if its parts in the rows `i ≰ a` are small. -/
theorem exists_lower_near {κ : ℝ} (hκ : 0 ≤ κ) (a : P') (x : PiLp 2 fun _ : K => D)
    (h : ∀ i, ¬ i ≤ a → ‖msk (fun k => row k = i) x‖ ≤ κ) :
    ∃ x' : PiLp 2 fun _ : K => D, (∀ k, ¬ row k ≤ a → x' k = 0) ∧
      ‖Φ x - Φ x'‖ ≤ ‖(Φ : (PiLp 2 fun _ : K => D) →L[ℂ] Y)‖ * (Fintype.card P' * κ) := by
  refine ⟨msk (fun k => row k ≤ a) x, fun k hk => ite_eq_right hk, ?_⟩
  have h1 : x - msk (fun k => row k ≤ a) x = ∑ i : P', if i ≤ a then 0 else msk (fun k => row k = i) x := by
    refine piLp_ext fun k => ?_
    rw [piLp_sum_apply, Finset.sum_eq_single (row k)]
    · change x k - (if row k ≤ a then x k else 0) = _
      by_cases hk : row k ≤ a
      · rw [ite_eq_left hk, ite_eq_left hk, sub_self]
        rfl
      · rw [ite_eq_right hk, ite_eq_right hk, sub_zero]
        exact (ite_eq_left rfl).symm
    · intro i _ hi
      split_ifs
      · rfl
      · exact ite_eq_right fun h2 => hi h2.symm
    · exact fun h2 => absurd (Finset.mem_univ _) h2
  rw [← map_sub]
  refine ((Φ : (PiLp 2 fun _ : K => D) →L[ℂ] Y).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [h1]
  refine sum_norm_le_card fun i => ?_
  split_ifs with hi
  · rwa [norm_zero]
  · exact h i hi

/-- A vector is close to the orthogonal complement of the upper space of `a` if it is almost orthogonal to the vectors
in the columns `k ≱ a`. -/
theorem exists_upper_near {κ : ℝ} (hκ : 0 ≤ κ) (a : P') (y : Y)
    (h : ∀ i, ¬ a ≤ i → ∀ z : PiLp 2 fun _ : K => D, ‖(inner ℂ (Φ (msk (fun k => col k = i) z)) y : ℂ)‖ ≤ κ * ‖z‖) :
    ∃ w : Y, (∀ x : PiLp 2 fun _ : K => D, (∀ k, a ≤ col k → x k = 0) → inner ℂ w (Φ x) = 0) ∧
      ‖y - w‖ ≤ ‖(Φ.symm : Y →L[ℂ] PiLp 2 fun _ : K => D)‖ * (Fintype.card P' * κ) := by
  let U₀ : Submodule ℂ (PiLp 2 fun _ : K => D) :=
    { carrier := {x | ∀ k, a ≤ col k → x k = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {x x'} hx hx' k hk => by
        change x k + x' k = 0
        rw [hx k hk, hx' k hk, add_zero]
      smul_mem' := fun c x hx k hk => by
        change c • x k = 0
        rw [hx k hk, smul_zero] }
  let U : Submodule ℂ Y := U₀.map (Φ : (PiLp 2 fun _ : K => D) →ₗ[ℂ] Y)
  obtain ⟨q, hq, w, hw, hy⟩ := Submodule.exists_add_mem_mem_orthogonal (K := U) y
  obtain ⟨x, hx, rfl⟩ := hq
  change y = Φ x + w at hy
  refine ⟨w, fun x' hx' => Submodule.inner_left_of_mem_orthogonal (K := U) ⟨x', hx', rfl⟩ hw, ?_⟩
  rw [hy, add_sub_cancel_right]
  have h1 : inner ℂ (Φ x) y = inner ℂ (Φ x) (Φ x) := by
    have h0 : inner ℂ (Φ x) w = 0 := Submodule.inner_right_of_mem_orthogonal (K := U) ⟨x, hx, rfl⟩ hw
    rw [hy, inner_add_right, h0, add_zero]
  have h2 : ‖(inner ℂ (Φ x) y : ℂ)‖ ≤ Fintype.card P' * (κ * ‖x‖) := by
    have h3 : inner ℂ (Φ x) y = ∑ i, inner ℂ (Φ (msk (fun k => col k = i) x)) y := by
      rw [← sum_inner, ← map_sum, sum_msk]
    rw [h3]
    refine sum_norm_le_card fun i => ?_
    by_cases hi : a ≤ i
    · have h4 : msk (fun k => col k = i) x = 0 := piLp_ext fun k => by
        rw [msk_apply]
        split_ifs with h5
        · exact hx k (h5 ▸ hi)
        · rfl
      rw [h4, map_zero, inner_zero_left, norm_zero]
      positivity
    · exact h i hi x
  rw [h1, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h2
  have h3 : ‖x‖ ≤ ‖(Φ.symm : Y →L[ℂ] PiLp 2 fun _ : K => D)‖ * ‖Φ x‖ := by
    have h4 := (Φ.symm : Y →L[ℂ] PiLp 2 fun _ : K => D).le_opNorm (Φ x)
    change ‖Φ.symm (Φ x)‖ ≤ _ at h4
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h4
  have h5 : (0 : ℝ) ≤ Fintype.card P' * κ := by positivity
  rcases eq_or_lt_of_le (norm_nonneg (Φ x)) with h6 | h6
  · rw [← h6]
    positivity
  · have h7 : ‖Φ x‖ * ‖Φ x‖ ≤ ‖(Φ.symm : Y →L[ℂ] PiLp 2 fun _ : K => D)‖ * (Fintype.card P' * κ) * ‖Φ x‖ := by
      have h8 := mul_le_mul_of_nonneg_left h3 h5
      rw [← sq]
      linarith
    exact le_of_mul_le_mul_right h7 h6

include horth in
/-- **The main step of part (d).** -/
theorem exists_block {κ M η : ℝ} (hκ : 0 < κ) (h1 : M < κ * |lam false|)
    (h2 : |lam true| * (1 + Fintype.card (Om P')) * M < κ)
    (h3 : ‖(Φ : (PiLp 2 fun _ : K => D) →L[ℂ] Y)‖ * (Fintype.card P' * κ) < η)
    (h4 : ‖(Φ.symm : Y →L[ℂ] PiLp 2 fun _ : K => D)‖ * (Fintype.card P' * κ) < η) {f g : GB P' F}
    (hf : ‖gl row col Φ e hlam f‖ ≤ M) (hg : ‖gl row col Φ e hlam g‖ ≤ M)
    (hsep : ∀ a : P', (∃ x : PiLp 2 fun _ : K => D, (∀ k, ¬ row k ≤ a → x k = 0) ∧
      ‖Φ (cc col (uu e false f)) - Φ x‖ < η) → ¬ ∃ w : Y, (∀ x : PiLp 2 fun _ : K => D, (∀ k, a ≤ col k → x k = 0) →
        inner ℂ w (Φ x) = 0) ∧ ‖Φ (cc col (uu e true g)) - w‖ < η) :
    ∃ p : Om P', uu e false f p ≠ 0 ∧
      ∃ z, inner ℂ (gl row col Φ e hlam (sg p (e true z))) (gl row col Φ e hlam g) ≠ 0 := by
  let I : Finset P' := Finset.univ.filter fun i => κ < ‖msk (fun k => row k = i) (cc col (uu e false f))‖
  by_contra hcon
  -- all elements of `I` are below all columns that are seen by `g`
  have h5 : ∀ i ∈ I, ∀ k, (∃ z : PiLp 2 fun _ : K => D, ‖z‖ ≤ 1 ∧
      κ < ‖(inner ℂ (Φ (msk (fun l => col l = k) z)) (Φ (cc col (uu e true g))) : ℂ)‖) → i ≤ k := by
    rintro i hi k ⟨z, hz, hz'⟩
    by_contra hik
    exact hcon ⟨⟨(i, k), hik⟩, uu_ne_zero Φ hlam hf h1 (Finset.mem_filter.1 hi).2, z,
      inner_block_ne_zero Φ hlam horth hg h2 hz hz'⟩
  let a : P' := I.sup id
  obtain ⟨x, hx1, hx2⟩ := exists_lower_near (row := row) Φ hκ.le a (cc col (uu e false f)) fun i hi => by
    by_contra h6
    exact hi (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ i, not_le.1 h6⟩))
  obtain ⟨w, hw1, hw2⟩ := exists_upper_near (col := col) Φ hκ.le a (Φ (cc col (uu e true g))) fun i hi z => by
    have h6 : ∀ z : PiLp 2 fun _ : K => D, ‖z‖ ≤ 1 →
        ‖(inner ℂ (Φ (msk (fun l => col l = i) z)) (Φ (cc col (uu e true g))) : ℂ)‖ ≤ κ := fun z hz => by
      by_contra h7
      exact hi (Finset.sup_le fun j hj => h5 j hj i ⟨z, hz, not_le.1 h7⟩)
    rcases eq_or_ne z 0 with rfl | hz
    · rw [map_zero, map_zero, inner_zero_left, norm_zero, norm_zero, mul_zero]
    · have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
      have h7 := h6 (((‖z‖⁻¹ : ℝ) : ℂ) • z) (by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hz0.ne'])
      rw [map_smul, map_smul, inner_smul_left, norm_mul, Complex.conj_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hz0] at h7
      linarith
  exact hsep a ⟨x, hx1, lt_of_le_of_lt hx2 h3⟩ ⟨w, hw1, lt_of_le_of_lt hw2 h4⟩

end Block

end FinInv.CompLat
