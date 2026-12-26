import FinInv.GenRun

/-!
# From a label of a late lattice to a label of an earlier one

The notation is that of `FinInv/GenRun.lean`: `R : GT Sig`, and `e : Emt R.tw H` is a limit space. For `a ∈ P_n` the
operator `pp e n a` is the orthogonal projection onto the lower or the upper space of `a` in `E_n`.

Let `v, w ∈ H`, and suppose that `a ∈ P_{m+d}` is a label with `pp a v ≈ v` and `pp a w ≈ 0`. The projection of `v` to
the copies of `E_m` in `E_{m+d}` is the same in all copies. So for most copies `c` the label `cm c a ∈ P_m` has the
same property. This file contains two cases in which it follows for a single label.

* `rs e m v`: the distance of `v` from `E_m`. `tendsto_rs`: it tends to `0`.
* `sum_copies`, `sum_copies'`: the sum over all copies of the squares of the errors of the labels `cm c a`.
* `push_fixed`, `push_fixed'`: if all labels `cm c a` are equal to `q`, then `q` has the property.
* `push_one`, `push_one'`: if there are only two maps `P_{m+1} → P_m` in the step, then the image `φ_α(a)` of a label
  `a ∈ P_{m+1}` under each of them has the property. The error is at most twice the old one plus terms that tend to `0`
  for `m → ∞`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.FinHt

open Filter Topology FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Gen ISP ISP.Base41 Classical Polynomial

variable {Sig : Set ℂ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : GT Sig}
  (e : Emt R.tw H)

/-- The distance of `v` from `E_m`. -/
noncomputable def rs (m : ℕ) (v : H) : ℝ := ‖v - io e m (pj e m v)‖

theorem rs_nonneg (m : ℕ) (v : H) : 0 ≤ rs e m v := norm_nonneg _

theorem tendsto_rs (v : H) : Tendsto (fun m => rs e m v) atTop (𝓝 0) :=
  (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_io_pj e v)).congr fun _ => norm_sub_rev _ _

/-- The labels of the copies act on the parts of the diagonal vector. -/
theorem copies_aux (m d : ℕ) (a : R.P (m + d)) (x : (R.lv m).E) (τ : ℂ) :
    ∑ c, ‖sp R m (sgn m) (GT.cm R m d c a) x - τ • x‖ ^ 2 ≤ Fintype.card (GT.Cp R m d) *
      (‖pp e (m + d) a (io e m x) - τ • io e m x‖ + 4 * R.lam m * ‖x‖) ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = (((√(Fintype.card (GT.Cp R m d)) : ℝ) : ℂ)⁻¹) := ⟨_, rfl⟩
  have hc := card_cp_pos R m d
  have ht2 : ‖t‖ ^ 2 = (Fintype.card (GT.Cp R m d) : ℝ)⁻¹ := by
    rw [ht, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hc.le]
  obtain ⟨J, hJ⟩ : ∃ J, J = jl R m d fun _ => t • x := ⟨_, rfl⟩
  have h1 : io e (m + d) J = io e m x := by rw [hJ, ht]; exact io_jl m e x d
  have h2 : ‖J‖ = ‖x‖ := by rw [← (io e (m + d)).norm_map, h1, (io e m).norm_map]
  have h3 := sp_jl (R := R) m d a fun _ => t • x
  rw [← hJ, h2] at h3
  have h4 : ‖sp R (m + d) (sgn (m + d)) a J - τ • J‖ = ‖pp e (m + d) a (io e m x) - τ • io e m x‖ := by
    rw [← h1, pp_apply, pj_io, ← map_smul, ← map_sub, (io e (m + d)).norm_map]
  have h5 : (jl R m d fun c => t • (sp R m (sgn m) (GT.cm R m d c a) x - τ • x)) =
      (sp R (m + d) (sgn (m + d)) a J - τ • J) - (sp R (m + d) (sgn (m + d)) a J -
        jl R m d fun c => sp R m (sgn m) (GT.cm R m d c a) (t • x)) := by
    rw [hJ, sub_sub_sub_cancel_left, ← map_smul, ← map_sub]
    refine congrArg _ (funext fun c => ?_)
    change t • (_ - τ • x) = sp R m (sgn m) (GT.cm R m d c a) (t • x) - τ • t • x
    rw [map_smul, smul_sub, smul_comm t τ]
  have h6 := norm_sq_jl R m d fun c => t • (sp R m (sgn m) (GT.cm R m d c a) x - τ • x)
  have h7 : ‖jl R m d fun c => t • (sp R m (sgn m) (GT.cm R m d c a) x - τ • x)‖ ≤
      ‖pp e (m + d) a (io e m x) - τ • io e m x‖ + 4 * R.lam m * ‖x‖ := by
    rw [h5, ← h4]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl h3)
  have h8 := pow_le_pow_left₀ (norm_nonneg _) h7 2
  rw [h6] at h8
  simp only [norm_smul, mul_pow, ht2] at h8
  rwa [← Finset.mul_sum, inv_mul_le_iff₀ hc] at h8

/-- The bound for the first vector. -/
theorem err_one (m n : ℕ) (a : R.P n) (v : H) :
    ‖pp e n a (io e m (pj e m v)) - (1 : ℂ) • io e m (pj e m v)‖ + 4 * R.lam m * ‖pj e m v‖ ≤
      ‖pp e n a v - v‖ + 2 * rs e m v + 4 * R.lam m * ‖v‖ := by
  have h1 : pp e n a (io e m (pj e m v)) - (1 : ℂ) • io e m (pj e m v) =
      (pp e n a v - v) - (pp e n a (v - io e m (pj e m v)) - (v - io e m (pj e m v))) := by
    rw [one_smul, map_sub]
    abel
  have h2 := norm_pp_le e n a (v - io e m (pj e m v))
  have h3 := norm_sub_le (pp e n a (v - io e m (pj e m v))) (v - io e m (pj e m v))
  have h4 := norm_sub_le (pp e n a v - v) (pp e n a (v - io e m (pj e m v)) - (v - io e m (pj e m v)))
  have h5 := mul_le_mul_of_nonneg_left (norm_pj_le e m v) (show 0 ≤ 4 * R.lam m by linarith [R.lam_pos m])
  rw [h1]
  unfold rs
  linarith

/-- The bound for the second vector. -/
theorem err_zero (m n : ℕ) (a : R.P n) (w : H) :
    ‖pp e n a (io e m (pj e m w)) - (0 : ℂ) • io e m (pj e m w)‖ + 4 * R.lam m * ‖pj e m w‖ ≤
      ‖pp e n a w‖ + rs e m w + 4 * R.lam m * ‖w‖ := by
  have h1 : pp e n a (io e m (pj e m w)) - (0 : ℂ) • io e m (pj e m w) =
      pp e n a w - pp e n a (w - io e m (pj e m w)) := by
    rw [zero_smul, sub_zero, map_sub]
    abel
  have h2 := norm_pp_le e n a (w - io e m (pj e m w))
  have h4 := norm_sub_le (pp e n a w) (pp e n a (w - io e m (pj e m w)))
  have h5 := mul_le_mul_of_nonneg_left (norm_pj_le e m w) (show 0 ≤ 4 * R.lam m by linarith [R.lam_pos m])
  rw [h1]
  unfold rs
  linarith

/-- **The sum over the copies** for `v`. -/
theorem sum_copies (m d : ℕ) (a : R.P (m + d)) (v : H) :
    ∑ c, ‖sp R m (sgn m) (GT.cm R m d c a) (pj e m v) - pj e m v‖ ^ 2 ≤ Fintype.card (GT.Cp R m d) *
      (‖pp e (m + d) a v - v‖ + 2 * rs e m v + 4 * R.lam m * ‖v‖) ^ 2 := by
  have h1 := copies_aux e m d a (pj e m v) 1
  simp only [one_smul ℂ (pj e m v)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (err_one e m (m + d) a v) 2) (Nat.cast_nonneg _))
  have := R.lam_pos m
  positivity

/-- **The sum over the copies** for `w`. -/
theorem sum_copies' (m d : ℕ) (a : R.P (m + d)) (w : H) :
    ∑ c, ‖sp R m (sgn m) (GT.cm R m d c a) (pj e m w)‖ ^ 2 ≤ Fintype.card (GT.Cp R m d) *
      (‖pp e (m + d) a w‖ + rs e m w + 4 * R.lam m * ‖w‖) ^ 2 := by
  have h1 := copies_aux e m d a (pj e m w) 0
  simp only [zero_smul ℂ (pj e m w), sub_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (err_zero e m (m + d) a w) 2) (Nat.cast_nonneg _))
  have := R.lam_pos m
  positivity

/-- From `E_m` to `H`. -/
theorem pp_sub_le (m : ℕ) (q : R.P m) (v : H) :
    ‖pp e m q v - v‖ ≤ ‖sp R m (sgn m) q (pj e m v) - pj e m v‖ + rs e m v := by
  have h1 : pp e m q v - v = io e m (sp R m (sgn m) q (pj e m v) - pj e m v) - (v - io e m (pj e m v)) := by
    rw [pp_apply, map_sub]
    abel
  rw [h1, ← (io e m).norm_map (sp R m (sgn m) q (pj e m v) - pj e m v)]
  exact norm_sub_le _ _

theorem norm_pp (m : ℕ) (q : R.P m) (w : H) : ‖pp e m q w‖ = ‖sp R m (sgn m) q (pj e m w)‖ := by
  rw [pp_apply, (io e m).norm_map]

/-- **All copies have the same label.** -/
theorem push_fixed {m d : ℕ} {a : R.P (m + d)} {q : R.P m} (h : ∀ c, GT.cm R m d c a = q) (v : H) :
    ‖pp e m q v - v‖ ≤ ‖pp e (m + d) a v - v‖ + 3 * rs e m v + 4 * R.lam m * ‖v‖ := by
  have h1 := sum_copies e m d a v
  rw [Finset.sum_congr rfl fun c _ => by rw [h c], Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 := le_of_mul_le_mul_left h1 (card_cp_pos R m d)
  have h3 : 0 ≤ ‖pp e (m + d) a v - v‖ + 2 * rs e m v + 4 * R.lam m * ‖v‖ := by
    have := R.lam_pos m
    have := rs_nonneg e m v
    positivity
  have h4 := (pow_le_pow_iff_left₀ (norm_nonneg _) h3 two_ne_zero).1 h2
  linarith [pp_sub_le e m q v]

theorem push_fixed' {m d : ℕ} {a : R.P (m + d)} {q : R.P m} (h : ∀ c, GT.cm R m d c a = q) (w : H) :
    ‖pp e m q w‖ ≤ ‖pp e (m + d) a w‖ + rs e m w + 4 * R.lam m * ‖w‖ := by
  have h1 := sum_copies' e m d a w
  rw [Finset.sum_congr rfl fun c _ => by rw [h c], Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have h2 := le_of_mul_le_mul_left h1 (card_cp_pos R m d)
  have h3 : 0 ≤ ‖pp e (m + d) a w‖ + rs e m w + 4 * R.lam m * ‖w‖ := by
    have := R.lam_pos m
    have := rs_nonneg e m w
    positivity
  rw [norm_pp]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h3 two_ne_zero).1 h2

/-- The copies of one step, if there are two maps. -/
theorem card_cp_one {m : ℕ} (h : Fintype.card (R.A m) = 2) : (Fintype.card (GT.Cp R m 1) : ℝ) = 4 := by
  have h1 := card_cp R m 0
  have h2 : (Fintype.card (GT.Cp R m 0) : ℝ) = 1 := by exact_mod_cast Fintype.card_unit
  have h3 : (Fintype.card (R.A (m + 0)) : ℝ) = 2 := by exact_mod_cast h
  rw [h2, h3] at h1
  exact h1.trans (by norm_num)

/-- One term of the sum over the copies. -/
theorem le_of_sum {m : ℕ} (h : Fintype.card (R.A m) = 2) (α : R.A m) (a : R.P (m + 1)) {f : R.P m → ℝ}
    (hf : ∀ q, 0 ≤ f q) {E : ℝ} (hE : 0 ≤ E) (hs : ∑ c, f (GT.cm R m 1 c a) ^ 2 ≤ Fintype.card (GT.Cp R m 1) * E ^ 2) :
    f (R.φ m α a) ≤ 2 * E := by
  let c : GT.Cp R m 1 := ((false, α), ())
  have h1 : f (R.φ m α a) ^ 2 ≤ ∑ c, f (GT.cm R m 1 c a) ^ 2 :=
    Finset.single_le_sum (f := fun c => f (GT.cm R m 1 c a) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  rw [card_cp_one h] at hs
  refine (pow_le_pow_iff_left₀ (hf _) (by positivity) two_ne_zero).1 ?_
  linarith

/-- **One step back.** -/
theorem push_one {m : ℕ} (h : Fintype.card (R.A m) = 2) (α : R.A m) (a : R.P (m + 1)) (v : H) :
    ‖pp e m (R.φ m α a) v - v‖ ≤ 2 * ‖pp e (m + 1) a v - v‖ + 5 * rs e m v + 8 * R.lam m * ‖v‖ := by
  have h1 := le_of_sum h α a (f := fun q => ‖sp R m (sgn m) q (pj e m v) - pj e m v‖) (fun _ => norm_nonneg _)
    (by have := R.lam_pos m; have := rs_nonneg e m v; positivity) (sum_copies e m 1 a v)
  linarith [pp_sub_le e m (R.φ m α a) v]

theorem push_one' {m : ℕ} (h : Fintype.card (R.A m) = 2) (α : R.A m) (a : R.P (m + 1)) (w : H) :
    ‖pp e m (R.φ m α a) w‖ ≤ 2 * ‖pp e (m + 1) a w‖ + 2 * rs e m w + 8 * R.lam m * ‖w‖ := by
  have h1 := le_of_sum h α a (f := fun q => ‖sp R m (sgn m) q (pj e m w)‖) (fun _ => norm_nonneg _)
    (by have := R.lam_pos m; have := rs_nonneg e m w; positivity) (sum_copies' e m 1 a w)
  rw [norm_pp]
  linarith

end FinInv.FinHt
