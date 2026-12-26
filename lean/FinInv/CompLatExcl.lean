import FinInv.CompLatClus

/-!
# There are no other invariant subspaces

The notation is that of `FinInv/CompLatProj.lean`. This is Proposition 7.1 of T. S. Tomar, "Compact lattices of
invariant subspaces", version 3. If `⟨q(T)v, w⟩ = 0` for all polynomials `q`, then there is `c ∈ X` with `v ∈ H_c` and
`w ⊥ H_c`. As the paper says, Steps 1 to 3, that is, everything after (7.1), are those of H. Liu and Q. Guo, and the
underlying argument originates in the paper Hexagon 2612.00240 of Claude (Anthropic).

* `cp_lk`, `norm_sq_lk_le`, `inner_cj_bd`: for `x ∈ E_{m+1}` the vectors `L_κ x = |K|^{1/2} (V* x)_κ`, the mean of the
  numbers `‖L_κ x - u‖²`, and `⟨y, V (⊕ G_κ) V* x⟩` as the mean of the numbers `⟨L_κ y, G_κ L_κ x⟩`.
* `exists_eps`: if there is no such `c`, there are `ε > 0` and `n₀` such that for all `n ≥ n₀` and `a ∈ ℒ_n` the
  distance of `v` from the lower space of `a` or the distance of `w` from the complement of the upper space of `a` is at
  least `ε`. Otherwise Lemma 6.3 gives `c`.
* `step_one`: a large even `n` and vectors `v₀, w₀ ∈ E_n` near `v`, `w`. For all `x, y ∈ E_{n+1}` there is
  `U ∈ 𝒥(E_{n+1})₁` with `μ ≤ Re ⟨y, U x⟩ + Λ (‖x - v₀‖² + ‖y - w₀‖²)`, by the test of the step `n`.
* `step_up`, `iterate`: this inequality holds in all `E_m`, `m > n`, with a small additional term, and for `m > n + 1`
  with operators `U` that are close to polynomials in `T`.
* `exists_pair`: **Proposition 7.1**. For `x` and `y` take the projections of `v` and `w` to `E_m`. The first term tends
  to `0`, and the other terms are smaller than `μ/2`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Filter Topology FinInv.Base0 FinInv.Q81 ISP ISP.Base41 Classical Polynomial

universe u

/-! ### Means over the copies -/

section Means

variable {ι E E' : Type} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'] (V : (PiLp 2 fun _ : ι => E) →ₗᵢ[ℂ] E')

/-- The vector `L_κ x = |K|^{1/2} (V* x)_κ`. -/
noncomputable def lk (x : E') (i : ι) : E := ((√(Fintype.card ι) : ℝ) : ℂ) • (iadj V x) i

theorem sqrt_card_ne_zero (ι : Type) [Fintype ι] [Nonempty ι] : ((√(Fintype.card ι) : ℝ) : ℂ) ≠ 0 := by
  have h1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h1).ne'

theorem cp_lk (x : E') : cp (lk V x) = iadj V x := piLp_ext fun _ => inv_smul_smul₀ (sqrt_card_ne_zero ι) _

theorem norm_sq_lk_le (x : E') (u : E) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖lk V x i - u‖ ^ 2 ≤ ‖x - V (cp fun _ => u)‖ ^ 2 := by
  have h1 : (cp fun i => lk V x i - u) = iadj V (x - V (cp fun _ => u)) := by
    rw [← cp_sub, map_sub, iadj_apply]
    exact congrArg (· - _) (cp_lk V x)
  rw [← norm_sq_cp fun i => lk V x i - u, h1]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_iadj_le V _) 2

theorem norm_sq_lk_le' (x : E') : (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖lk V x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← norm_sq_cp (lk V x), show cp (lk V x) = iadj V x from cp_lk V x]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_iadj_le V _) 2

theorem inner_cj_bd (G : ι → E →L[ℂ] E) (x y : E') : (inner ℂ y (cj V (bd G) x)).re =
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, (inner ℂ (lk V y i) (G i (lk V x i))).re := by
  have hA : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : (inner ℂ y (cj V (bd G) x) : ℂ) = inner ℂ (iadj V y) (bd G (iadj V x)) := by
    rw [cj_apply, ← inner_conj_symm, ← inner_iadj, inner_conj_symm]
  rw [h1, PiLp.inner_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (inner ℂ (lk V y i) (G i (lk V x i)) : ℂ) =
      ((Fintype.card ι : ℝ) : ℂ) * inner ℂ ((iadj V y) i) (G i ((iadj V x) i)) := by
    unfold lk
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hA.le]
  rw [h2, Complex.re_ofReal_mul, inv_mul_cancel_left₀ hA.ne']
  rfl

theorem mean_le {μ Λ s B C : ℝ} {a b b' c c' : ι → ℝ} (h : ∀ i, μ ≤ a i + Λ * (b i + b' i) + s * (c i + c' i))
    (hΛ : 0 ≤ Λ) (hs : 0 ≤ s) (hB : (Fintype.card ι : ℝ)⁻¹ * ∑ i, b i + (Fintype.card ι : ℝ)⁻¹ * ∑ i, b' i ≤ B)
    (hC : (Fintype.card ι : ℝ)⁻¹ * ∑ i, c i + (Fintype.card ι : ℝ)⁻¹ * ∑ i, c' i ≤ C) :
    μ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, a i + Λ * B + s * C := by
  have hA : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hA.le)
  rw [inv_mul_cancel_left₀ hA.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left hB hΛ
  have h4 := mul_le_mul_of_nonneg_left hC hs
  refine h2.trans (le_trans (le_of_eq ?_) (add_le_add (add_le_add le_rfl h3) h4))
  ring

end Means

section Excl

variable {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] {χ : ℕ → X → ℝ} [hχ : Fact (IsDetermining χ)]
  {Sig : Set ℂ} {ζ : ℕ → ℂ} {R : Run χ Sig ζ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (e : Emt R.tw H)

/-- The two distances in (7.1) are not both small. -/
def Far (v w : H) (ε : ℝ) (n : ℕ) (a : R.lat n) : Prop :=
  (∀ g ∈ bl (R.st n).lv.lev (Sel false a), ε ≤ ‖v - io e n g‖) ∨
    ∀ g, (∀ u ∈ bl (R.st n).lv.lev (Sel true a), inner ℂ g u = 0) → ε ≤ ‖w - io e n g‖

/-- **(7.1).** -/
theorem exists_eps [CompactSpace X] {v w : H} (hcon : ¬ ∃ c, Pz e c v = v ∧ Pz e c w = 0) :
    ∃ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ a : R.lat n, Far e v w ε n a := by
  by_contra h
  have h1 : ∀ j : ℕ, ∃ n ≥ j, ∃ a : R.lat n, ¬ Far e v w (1 / ((j : ℝ) + 1)) n a := fun j => by
    by_contra h2
    push Not at h2
    exact h ⟨_, Nat.one_div_pos_of_nat, j, h2⟩
  choose ψ hψ L hL using h1
  have h2 : ∀ j, (∃ g ∈ bl (R.st (ψ j)).lv.lev (Sel false (L j)), ‖v - io e (ψ j) g‖ < 1 / ((j : ℝ) + 1)) ∧
      ∃ g, (∀ u ∈ bl (R.st (ψ j)).lv.lev (Sel true (L j)), inner ℂ g u = 0) ∧
        ‖w - io e (ψ j) g‖ < 1 / ((j : ℝ) + 1) := fun j => by
    have h3 := hL j
    unfold Far at h3
    push Not at h3
    exact h3
  have h0 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h0' : Tendsto (fun j : ℕ => 2 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have h3 := h0.const_mul 2
    rwa [mul_zero] at h3
  obtain ⟨c, c1, c2, -⟩ := exists_clus e (tendsto_atTop_mono hψ tendsto_id) L (fun _ => false) (v := v) (w := w) (by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h0')
    obtain ⟨⟨g, hg, hg1⟩, -⟩ := h2 j
    have h3 : pl e (ψ j) false (L j) v - v = pl e (ψ j) false (L j) (v - io e (ψ j) g) - (v - io e (ψ j) g) := by
      rw [map_sub, pl_io, selProj_of_mem _ hg]
      abel
    rw [h3]
    have h4 := norm_pl_le e (ψ j) false (L j) (v - io e (ψ j) g)
    refine (norm_sub_le _ _).trans ?_
    linarith) (by
    refine squeeze_zero_norm (fun j => ?_) h0
    obtain ⟨-, g, hg, hg1⟩ := h2 j
    have h3 : pl e (ψ j) false (L j) w = pl e (ψ j) false (L j) (w - io e (ψ j) g) := by
      rw [map_sub, pl_io, selProj_eq_zero _ fun u hu => hg u (lower_le_sel _ true _ hu), map_zero, sub_zero]
    rw [h3]
    exact (norm_pl_le e _ _ _ _).trans hg1.le)
  exact hcon ⟨c, c1, c2⟩

/-- The distance of a vector `v₀` near `v` from a vector of a space. -/
theorem far_aux {n : ℕ} {v : H} {v₀ : (R.st n).lv.E} {r l : ℝ} (hr : 0 < r) (hl : l ≤ r) (hv : ‖io e n v₀ - v‖ ≤ r / 4)
    {g : (R.st (n + 1)).lv.E} (hg : 4 * r ≤ ‖v - io e (n + 1) g‖) : √2 * r + l ≤ ‖R.J n v₀ - g‖ := by
  have h1 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h2 : ‖v - io e (n + 1) g‖ ≤ r / 4 + ‖R.J n v₀ - g‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (io e n v₀) _).trans (add_le_add ?_ (le_of_eq ?_))
    · rwa [norm_sub_rev]
    · rw [← io_J e n v₀, ← map_sub, (io e (n + 1)).norm_map]
  have h3 := mul_le_mul_of_nonneg_right h1 hr.le
  linarith

/-- **Step 1.** -/
theorem step_one {n : ℕ} (hn : Even n) {v w : H} {v₀ w₀ : (R.st n).lv.E} {r : ℝ} (hr : 0 < r) (hl : R.lam n ≤ r)
    (hv : ‖io e n v₀ - v‖ ≤ r / 4) (hw : ‖io e n w₀ - w‖ ≤ r / 4) (hvw : R.lam n * (‖v‖ + ‖w‖ + 2 * r) ≤ 1)
    (hfar : ∀ a, Far e v w (4 * r) (n + 1) a) : ∃ μ : ℝ, 0 < μ ∧ 4 * R.lam (n + 1) ≤ μ * R.lam n ^ 2 ∧
      ∀ x y : (R.st (n + 1)).lv.E, ∃ U ∈ (R.st (n + 1)).lv.lev.WW 2,
        μ ≤ (inner ℂ y (U x)).re + μ / r ^ 2 * (‖x - R.J n v₀‖ ^ 2 + ‖y - R.J n w₀‖ ^ 2) := by
  obtain ⟨μ, hμ, h1, h2⟩ := (R.sp n).test hn
  refine ⟨μ, hμ, h1, fun x y => ?_⟩
  by_cases h3 : r ^ 2 ≤ ‖x - R.J n v₀‖ ^ 2 + ‖y - R.J n w₀‖ ^ 2
  · refine ⟨0, IsLevel.zero_mem_WW _ 2, ?_⟩
    have h4 : μ / r ^ 2 * r ^ 2 = μ := div_mul_cancel₀ μ (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ μ / r ^ 2 by positivity)
    have h6 : (inner ℂ y ((0 : (R.st (n + 1)).lv.E →L[ℂ] (R.st (n + 1)).lv.E) x) : ℂ) = 0 := inner_zero_right y
    rw [h6, Complex.zero_re, zero_add]
    linarith
  push Not at h3
  have h4 : ‖x - R.J n v₀‖ ≤ r := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 ?_
    have := sq_nonneg ‖y - R.J n w₀‖
    linarith
  have h5 : ‖y - R.J n w₀‖ ≤ r := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 ?_
    have := sq_nonneg ‖x - R.J n v₀‖
    linarith
  have h6 : ∀ (z : H) (z₀ : (R.st n).lv.E) (x : (R.st (n + 1)).lv.E), ‖io e n z₀ - z‖ ≤ r / 4 → ‖x - R.J n z₀‖ ≤ r →
      ‖z‖ ≤ ‖v‖ + ‖w‖ → ‖x‖ ≤ 1 / R.lam n := fun z z₀ x hz hx hz' => by
    rw [le_div_iff₀ (R.lam_pos n), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (R.lam_pos n).le) hvw
    have h7 := norm_le_norm_add_norm_sub (R.J n z₀) x
    have h8 := norm_le_norm_add_norm_sub z (io e n z₀)
    rw [(R.J n).norm_map, norm_sub_rev] at h7
    rw [(io e n).norm_map, norm_sub_rev] at h8
    linarith
  obtain ⟨U, hU, h7⟩ := h2 r v₀ w₀ x y (h6 v v₀ x hv h4 (by have := norm_nonneg w; linarith))
    (h6 w w₀ y hw h5 (by have := norm_nonneg v; linarith)) h4 h5 fun a =>
      (hfar a).imp (fun h g hg => far_aux e hr hl hv (h g hg)) fun h g hg => far_aux e hr hl hw (h g hg)
  refine ⟨U, hU, h7.trans (le_add_of_nonneg_right (by positivity))⟩

/-- The inequality of Step 2 in `E_m`. -/
def Prp (R : Run χ Sig ζ) (m : ℕ) (μ Λ s : ℝ) (v w x y : (R.st m).lv.E)
    (U : (R.st m).lv.E →L[ℂ] (R.st m).lv.E) : Prop :=
  μ ≤ (inner ℂ y (U x)).re + Λ * (‖x - v‖ ^ 2 + ‖y - w‖ ^ 2) + s * (‖x‖ ^ 2 + ‖y‖ ^ 2)

/-- **Step 2**, from `E_m` to `E_{m+1}`. -/
theorem step_up {m : ℕ} {μ Λ s : ℝ} (hΛ : 0 ≤ Λ) (hs : 0 ≤ s) {v w : (R.st m).lv.E}
    (h : ∀ x y, ∃ U ∈ (R.st m).lv.lev.WW 2, Prp R m μ Λ s v w x y U) (x y : (R.st (m + 1)).lv.E) :
    ∃ U ∈ (R.st (m + 1)).lv.lev.WW 2, (∃ q : ℂ[X], ‖e.hat (m + 1) U - aeval e.T q‖ ≤ 2 * R.lam m) ∧
      Prp R (m + 1) μ Λ (s + R.lam m) (R.J m v) (R.J m w) x y U := by
  choose U hU h1 using fun i : Bool × (R.sp m).A => h (lk (R.sp m).V x i) (lk (R.sp m).V y i)
  obtain ⟨q, -, hq1, hq2, hq3⟩ := R.cert' e m U hU
  refine ⟨_, hq1, ⟨q, hq3⟩, ?_⟩
  have h2 := mean_le h1 hΛ hs (add_le_add (norm_sq_lk_le (R.sp m).V x v) (norm_sq_lk_le (R.sp m).V y w))
    (add_le_add (norm_sq_lk_le' (R.sp m).V x) (norm_sq_lk_le' (R.sp m).V y))
  rw [← inner_cj_bd] at h2
  generalize aeval (R.st (m + 1)).lv.S q = A at hq2 ⊢
  generalize cj (R.sp m).V (bd U) = B at hq2 h2
  have h3 : (inner ℂ y (B x)).re ≤ (inner ℂ y (A x)).re + R.lam m * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have h4 : (inner ℂ y (A x)).re - (inner ℂ y (B x)).re = (inner ℂ y ((A - B) x)).re := by
      rw [_root_.sub_apply, inner_sub_right, Complex.sub_re]
    have h5 : ‖(inner ℂ y ((A - B) x) : ℂ)‖ ≤ ‖y‖ * (R.lam m / 2 * ‖x‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ hq2 x)
        (norm_nonneg y))
    have h6 := (abs_le.1 (Complex.abs_re_le_norm (inner ℂ y ((A - B) x)))).1
    have h7 : ‖y‖ * (R.lam m / 2 * ‖x‖) ≤ R.lam m * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have h8 := mul_nonneg (R.lam_pos m).le (sq_nonneg (‖x‖ - ‖y‖))
      have h9 := mul_nonneg (R.lam_pos m).le (add_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖))
      linarith
    linarith
  unfold Prp
  change μ ≤ (inner ℂ y (A x)).re +
    Λ * (‖x - (R.sp m).V (cp fun _ => v)‖ ^ 2 + ‖y - (R.sp m).V (cp fun _ => w)‖ ^ 2) + _
  linarith

/-- **Step 2.** -/
theorem iterate {n : ℕ} {μ Λ : ℝ} (hΛ : 0 ≤ Λ) {v w : (R.st n).lv.E}
    (h : ∀ x y, ∃ U ∈ (R.st n).lv.lev.WW 2, Prp R n μ Λ 0 v w x y U) {m : ℕ} (hm : n ≤ m) :
    ∃ v' w' : (R.st m).lv.E, io e m v' = io e n v ∧ io e m w' = io e n w ∧
      ∀ x y, ∃ U ∈ (R.st m).lv.lev.WW 2, Prp R m μ Λ (∑ j ∈ Finset.Ico n m, R.lam j) v' w' x y U := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty]
    exact ⟨v, w, rfl, rfl, h⟩
  | succ m hm ih =>
    obtain ⟨v', w', h1, h2, h3⟩ := ih
    refine ⟨R.J m v', R.J m w', (io_J e m v').trans h1, (io_J e m w').trans h2, fun x y => ?_⟩
    obtain ⟨U, hU, -, h4⟩ := step_up e hΛ (Finset.sum_nonneg fun j _ => (R.lam_pos j).le) h3 x y
    rw [Finset.sum_Ico_succ_top hm]
    exact ⟨U, hU, h4⟩

/-- The first term in the inequality for the projections of `v` and `w`. -/
theorem norm_inner_pj_le {v w : H} (hvw : ∀ q : ℂ[X], inner ℂ w (aeval e.T q v) = 0) {m : ℕ} {c : ℝ}
    {U : (R.st m).lv.E →L[ℂ] (R.st m).lv.E} (hU : ‖U‖ ≤ 1) (hq : ∃ q : ℂ[X], ‖e.hat m U - aeval e.T q‖ ≤ c) :
    ‖(inner ℂ (pj e m w) (U (pj e m v)) : ℂ)‖ ≤
      ‖io e m (pj e m w) - w‖ * ‖v‖ + ‖w‖ * ‖io e m (pj e m v) - v‖ + ‖w‖ * (c * ‖v‖) := by
  obtain ⟨q, hq⟩ := hq
  have h1 : (inner ℂ (pj e m w) (U (pj e m v)) : ℂ) = inner ℂ (io e m (pj e m w)) (e.hat m U (io e m (pj e m v))) := by
    have h2 : e.hat m U (io e m (pj e m v)) = io e m (U (pj e m v)) := e.hat_self m U _
    rw [h2, (io e m).inner_map_map]
  obtain ⟨A, hA⟩ : ∃ A, A = e.hat m U := ⟨_, rfl⟩
  have hA1 : ‖A‖ ≤ 1 := hA ▸ (e.norm_hat_le m U).trans hU
  have hA2 : ∀ x, ‖A x‖ ≤ ‖x‖ := fun x => by
    have h3 := A.le_of_opNorm_le hA1 x
    rwa [one_mul] at h3
  rw [← hA] at hq h1
  have h2 : (inner ℂ (pj e m w) (U (pj e m v)) : ℂ) = inner ℂ (io e m (pj e m w) - w) (A (io e m (pj e m v))) +
      inner ℂ w (A (io e m (pj e m v) - v)) + inner ℂ w ((A - aeval e.T q) v) := by
    rw [h1, _root_.sub_apply, inner_sub_right, hvw q, map_sub, inner_sub_right, inner_sub_left]
    ring
  rw [h2]
  have h3 : ‖io e m (pj e m v)‖ ≤ ‖v‖ := by
    rw [(io e m).norm_map]
    exact norm_pj_le e m v
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((hA2 _).trans h3) (norm_nonneg _))
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hA2 _) (norm_nonneg _))
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ hq v)
      (norm_nonneg _))

/-- Vectors of a common level with an even index near `v` and `w`. -/
theorem exists_even (v w : H) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ n ≥ N, Even n ∧ ∃ v₀ w₀ : (R.st n).lv.E,
    ‖io e n v₀ - v‖ < δ ∧ ‖io e n w₀ - w‖ < δ := by
  obtain ⟨m₁, h1, v₁, hv⟩ := exists_near e v hδ N
  obtain ⟨m₂, h2, w₂, hw⟩ := exists_near e w hδ m₁
  obtain ⟨v₀, hv₀⟩ := exists_lift e (show m₁ ≤ 2 * m₂ by omega) v₁
  obtain ⟨w₀, hw₀⟩ := exists_lift e (show m₂ ≤ 2 * m₂ by omega) w₂
  exact ⟨2 * m₂, by omega, even_two_mul m₂, v₀, w₀, by rwa [hv₀], by rwa [hw₀]⟩

/-- **Proposition 7.1.** -/
theorem exists_pair [CompactSpace X] {v w : H} (hvw : ∀ q : ℂ[X], inner ℂ w (aeval e.T q v) = 0) :
    ∃ c, Pz e c v = v ∧ Pz e c w = 0 := by
  by_contra hcon
  obtain ⟨ε, hε, n₀, hfar⟩ := exists_eps e hcon
  obtain ⟨r, hr, hεr⟩ : ∃ r : ℝ, 0 < r ∧ ε = 4 * r := ⟨ε / 4, by linarith, by ring⟩
  rw [hεr] at hfar
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ M = 2 * (‖v‖ + ‖w‖ + 2 * r) := ⟨_, by positivity, rfl⟩
  have h1 : ∀ᶠ n in atTop, R.lam n ≤ r ∧ R.lam n * M ≤ 1 := by
    have h2 := R.tendsto_lam.mul_const M
    rw [zero_mul] at h2
    exact (R.tendsto_lam.eventually_le_const hr).and (h2.eventually_le_const one_pos)
  obtain ⟨N, hN⟩ := h1.exists_forall_of_atTop
  obtain ⟨n, hn, hne, v₀, w₀, hv, hw⟩ := exists_even e v w (show 0 < r / 4 by linarith) (max N n₀)
  obtain ⟨hl, hlM⟩ := hN n ((le_max_left _ _).trans hn)
  have hl0 := R.lam_pos n
  have hlM' : R.lam n * (‖v‖ + ‖w‖ + 2 * r) ≤ 1 / 2 := by
    rw [hM] at hlM
    linarith
  obtain ⟨μ, hμ, hμ1, h2⟩ := step_one e hne hr hl hv.le hw.le (hlM'.trans (by norm_num)) fun a =>
    hfar (n + 1) (((le_max_right _ _).trans hn).trans (Nat.le_succ n)) a
  -- the limit of the first term
  have h3 : Tendsto (fun m => ‖io e (m + 1) (pj e (m + 1) w) - w‖ * ‖v‖ + ‖w‖ * ‖io e (m + 1) (pj e (m + 1) v) - v‖ +
      ‖w‖ * (2 * R.lam m * ‖v‖)) atTop (𝓝 (0 * ‖v‖ + ‖w‖ * 0 + ‖w‖ * (2 * 0 * ‖v‖))) := by
    have h4 : ∀ x : H, Tendsto (fun m => ‖io e (m + 1) (pj e (m + 1) x) - x‖) atTop (𝓝 0) := fun x =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_io_pj e x)).comp (tendsto_add_atTop_nat 1)
    exact (((h4 w).mul_const _).add ((h4 v).const_mul _)).add (((R.tendsto_lam.const_mul 2).mul_const _).const_mul _)
  have h3' : (0 : ℝ) * ‖v‖ + ‖w‖ * 0 + ‖w‖ * (2 * 0 * ‖v‖) = 0 := by ring
  rw [h3'] at h3
  obtain ⟨m, hm, hmn⟩ :=
    ((h3.eventually_lt_const (show 0 < μ / 2 by linarith)).and (eventually_ge_atTop (n + 1))).exists
  have hΛ : 0 ≤ μ / r ^ 2 := by positivity
  obtain ⟨v', w', hv', hw', h4⟩ := iterate e (n := n + 1) (v := R.J n v₀) (w := R.J n w₀) hΛ (fun x y => by
    obtain ⟨U, hU, h5⟩ := h2 x y
    refine ⟨U, hU, ?_⟩
    unfold Prp
    rwa [zero_mul, add_zero]) hmn
  obtain ⟨U, hU, hq, h5⟩ := step_up e hΛ (Finset.sum_nonneg fun j _ => (R.lam_pos j).le) h4 (pj e (m + 1) v)
    (pj e (m + 1) w)
  have h6 := norm_inner_pj_le e hvw hU.1 hq
  have h7 := (le_abs_self _).trans (Complex.abs_re_le_norm (inner ℂ (pj e (m + 1) w) (U (pj e (m + 1) v))))
  -- the second term
  have h8 : ∀ (z : H) (z₀ : (R.st n).lv.E) (z' : (R.st m).lv.E), io e m z' = io e (n + 1) (R.J n z₀) →
      ‖io e n z₀ - z‖ < r / 4 → ‖pj e (m + 1) z - R.J m z'‖ ^ 2 ≤ r ^ 2 / 16 := fun z z₀ z' h9 h10 => by
    have h11 : pj e (m + 1) z - R.J m z' = pj e (m + 1) (z - io e n z₀) := by
      rw [map_sub, ← io_J e n z₀, ← h9, ← io_J e m z', pj_io]
    rw [h11]
    have h12 := (norm_pj_le e (m + 1) (z - io e n z₀)).trans (norm_sub_rev z _ ▸ h10.le)
    refine (pow_le_pow_left₀ (norm_nonneg _) h12 2).trans (le_of_eq ?_)
    ring
  have h9 := mul_le_mul_of_nonneg_left (add_le_add (h8 v v₀ v' hv' hv) (h8 w w₀ w' hw' hw)) hΛ
  have h10 : μ / r ^ 2 * (r ^ 2 / 16 + r ^ 2 / 16) = μ / 8 := by
    field_simp
    norm_num
  -- the third term
  have h11 : ∑ j ∈ Finset.Ico (n + 1) m, R.lam j + R.lam m ≤ μ * R.lam n ^ 2 / 2 := by
    rw [← Finset.sum_Ico_succ_top hmn]
    have h12 := R.sum_lam_le (show n + 1 ≤ m + 1 by omega)
    have h13 := R.lam_pos (m + 1)
    linarith
  have h12 : ‖pj e (m + 1) v‖ ^ 2 + ‖pj e (m + 1) w‖ ^ 2 ≤ (‖v‖ + ‖w‖ + 2 * r) ^ 2 := by
    have h13 := pow_le_pow_left₀ (norm_nonneg _) (norm_pj_le e (m + 1) v) 2
    have h14 := pow_le_pow_left₀ (norm_nonneg _) (norm_pj_le e (m + 1) w) 2
    have h15 : 0 ≤ ‖v‖ := norm_nonneg v
    have h16 : 0 ≤ ‖w‖ := norm_nonneg w
    have h17 := mul_nonneg h15 h16
    have h18 := mul_nonneg (add_nonneg h15 h16) hr.le
    have h19 := sq_nonneg r
    linarith
  have h13 : (R.lam n * (‖v‖ + ‖w‖ + 2 * r)) ^ 2 ≤ 1 / 4 :=
    (pow_le_pow_left₀ (by positivity) hlM' 2).trans (by norm_num)
  have h14 : (∑ j ∈ Finset.Ico (n + 1) m, R.lam j + R.lam m) * (‖pj e (m + 1) v‖ ^ 2 + ‖pj e (m + 1) w‖ ^ 2) ≤
      μ / 8 := by
    refine (mul_le_mul h11 h12 (by positivity) (by positivity)).trans ?_
    have h15 := mul_le_mul_of_nonneg_left h13 hμ.le
    have h16 : μ * R.lam n ^ 2 / 2 * (‖v‖ + ‖w‖ + 2 * r) ^ 2 = μ * (R.lam n * (‖v‖ + ‖w‖ + 2 * r)) ^ 2 / 2 := by ring
    rw [h16]
    linarith
  unfold Prp at h5
  linarith

end Excl

end FinInv.CompLat
