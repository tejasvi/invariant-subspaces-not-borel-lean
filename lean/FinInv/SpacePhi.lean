import FinInv.SpaceRun
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The operators `Φ(y)`

`phi : stmt_phi` (`FinInv/SpecSpaceOp.lean`). Let a scheme be given, let `φ_α` be random maps with the laws `b_z`
(`FinInv/SpaceLaw.lean`), and let `T` be the operator of `FinInv/SpaceRun.lean` for these maps. For `v ∈ L_n` let
`p_v` be the projection of `H` onto the lower space (for even `n`) or the upper space (for odd `n`) of `v` in `E_n`.

* `one_level`: for `x ∈ E_n` and `z ∈ L_{n+1}` the vector `p_z x` has distance at most `2 λ_n ‖x‖` from the vector with
  the components `|K|^{-1/2} p_{φ_κ(z)} x` on the copies of `E_n`. Here and in `mean_level` and `gram_level` the
  projection `p_z` at the level `n + 1` may be that of the lower or of the upper space.
* `mean_level`: so the projection of `p_z x` to `E_n` has distance at most `2 λ_n ‖x‖` from `yy z x = ∑_v b_z(v) p_v x`.
* `gram_level`: for `z ≠ z'` the numbers `⟨p_z x, p_{z'} x⟩` and `⟨yy z x, yy z' x⟩` differ by at most `4 λ_n ‖x‖²`,
  since the values of `φ_α` at `z` and `z'` are independent.
* `ph n y = ∑_v ν_n(y)(v) p_v`. `step_qh`, `far_ph`: by `t1` the projection of `ph N y x` to `E_n` is close to
  `ph n y x`, for `N ≥ n`.
* `cauchy_ph`: `ph n y x` converges for every `x ∈ H`. The numbers `‖ph n y x‖²` are almost increasing, and
  `‖ph N y x - ph n y x‖²` is almost `‖ph N y x‖² - ‖ph n y x‖²`. The limit is `Phi y x`; `continuous_Phi`.
* `var_le`: let `v_n = ⟨ph n a x, x⟩ - ‖ph n a x‖²`. If the condition in `t2` holds for `n`, then
  `v_{n+1} ≤ (1 - θ) v_n + 3 (2 λ_n + η_n) ‖x‖²` with `θ = ∑_z ν_{n+1}(a)(z)²`. In all cases this holds with `θ = 0`.
* `Phi_idem`: so `v_n → 0` for `a ∈ Z`, and `Phi a` is a projection. The statements on `Φ(y)` are those of Lemma 5.1 and
  of the first part of Proposition 5.3 of T. S. Tomar, "Operators with a prescribed space of invariant subspaces". There
  the proof that `Φ(a)` is a projection uses the copies of an earlier level (Lemma 5.2); the argument with the numbers
  `v_n` goes from one level to the next, as in version 1 of the paper.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Space

open Polynomial FinInv.Base0 FinInv.Q81 FinInv.CompLat ISP ISP.Base41 Classical Filter Topology

universe u

/-! ### Averages -/

section Averages

variable {ι E E' : Type} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']

theorem inner_cp (f g : ι → E) : inner ℂ (cp f) (cp g) = ((Fintype.card ι : ℝ) : ℂ)⁻¹ * ∑ i, inner ℂ (f i) (g i) := by
  have hA : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change inner ℂ ((((√(Fintype.card ι) : ℝ) : ℂ)⁻¹) • f i) ((((√(Fintype.card ι) : ℝ) : ℂ)⁻¹) • g i) = _
  rw [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hA]

/-- A linear combination of vectors of norm at most `c`. -/
theorem norm_sum_smul_le {S : Type} [Fintype S] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (c : S → ℝ)
    (f : S → F)
    {r : ℝ} (hf : ∀ v, ‖f v‖ ≤ r) : ‖∑ v, ((c v : ℝ) : ℂ) • f v‖ ≤ ell1 Finset.univ c * r := by
  unfold ell1
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf v) (abs_nonneg _)

/-- A convex combination of vectors of norm at most `r`. -/
theorem norm_convex_le {S : Type} [Fintype S] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {c : S → ℝ}
    (hc : IsProb Finset.univ c) {f : S → F} {r : ℝ} (hf : ∀ v, ‖f v‖ ≤ r) : ‖∑ v, ((c v : ℝ) : ℂ) • f v‖ ≤ r := by
  refine (norm_sum_smul_le c f hf).trans (le_of_eq ?_)
  unfold ell1
  rw [Finset.sum_congr rfl fun v _ => abs_of_nonneg (hc.nonneg v), hc.sum, one_mul]

end Averages

/-! ### Numbers -/

/-- Almost increasing bounded sequences. -/
theorem almost_mono {a c : ℕ → ℝ} {m : ℕ} {B : ℝ} (hB : ∀ n, a n ≤ B) (h : ∀ n N, m ≤ n → n ≤ N → a n - c n ≤ a N)
    (hc : Tendsto c atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : ∃ M ≥ m, ∀ n N, M ≤ n → n ≤ N → a N - a n ≤ ε := by
  obtain ⟨M₀, hM₀⟩ := (hc.eventually_lt_const (half_pos hε)).exists_forall_of_atTop
  obtain ⟨S, hS⟩ : ∃ S, S = sSup (a '' Set.Ici (max m M₀)) := ⟨_, rfl⟩
  have h1 : BddAbove (a '' Set.Ici (max m M₀)) := ⟨B, by rintro _ ⟨n, -, rfl⟩; exact hB n⟩
  obtain ⟨_, ⟨n₁, hn₁, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (Set.Nonempty.image a ⟨max m M₀, Set.mem_Ici.2 le_rfl⟩)
    (show S - ε / 2 < sSup (a '' Set.Ici (max m M₀)) by rw [← hS]; linarith)
  have hn₁' : max m M₀ ≤ n₁ := hn₁
  refine ⟨n₁, (le_max_left _ _).trans hn₁', fun n N hn hN => ?_⟩
  have h3 := h n₁ n ((le_max_left _ _).trans hn₁') hn
  have h4 := hM₀ n₁ ((le_max_right _ _).trans hn₁')
  have h5 : a N ≤ S := hS ▸ le_csSup h1 ⟨N, Set.mem_Ici.2 (hn₁'.trans (hn.trans hN)), rfl⟩
  linarith

/-- The recursion for `v_n`. -/
theorem tendsto_zero_of_rec {v θ c : ℕ → ℝ} {m : ℕ} (hv : ∀ n, 0 ≤ v n) (hθ : ∀ n, 0 ≤ θ n) (hθ1 : ∀ n, θ n ≤ 1)
    (hc : ∀ n, 0 ≤ c n) (hs : Summable c) (h : ∀ n ≥ m, v (n + 1) ≤ (1 - θ n) * v n + c n)
    (hd : Tendsto (fun M => ∑ n ∈ Finset.range M, θ n) atTop atTop) : Tendsto v atTop (𝓝 0) := by
  have h1 : ∀ n₀ ≥ m, ∀ N, n₀ ≤ N →
      v N ≤ Real.exp (-∑ n ∈ Finset.Ico n₀ N, θ n) * v n₀ + ∑ n ∈ Finset.Ico n₀ N, c n := fun n₀ hn₀ N hN => by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      have h2 := h N (hn₀.trans hN)
      have h3 : 1 - θ N ≤ Real.exp (-θ N) := by linarith [Real.add_one_le_exp (-θ N)]
      have h4 : 0 ≤ 1 - θ N := by linarith [hθ1 N]
      have hS : 0 ≤ ∑ n ∈ Finset.Ico n₀ N, c n := Finset.sum_nonneg fun n _ => hc n
      rw [Finset.sum_Ico_succ_top hN, Finset.sum_Ico_succ_top hN, neg_add, Real.exp_add]
      have h5 := mul_le_mul_of_nonneg_left ih h4
      have h6 : (1 - θ N) * (Real.exp (-∑ n ∈ Finset.Ico n₀ N, θ n) * v n₀) ≤
          Real.exp (-θ N) * (Real.exp (-∑ n ∈ Finset.Ico n₀ N, θ n) * v n₀) :=
        mul_le_mul_of_nonneg_right h3 (mul_nonneg (Real.exp_pos _).le (hv n₀))
      have h7 : (1 - θ N) * ∑ n ∈ Finset.Ico n₀ N, c n ≤ ∑ n ∈ Finset.Ico n₀ N, c n :=
        mul_le_of_le_one_left hS (by linarith [hθ N])
      have h8 : Real.exp (-∑ n ∈ Finset.Ico n₀ N, θ n) * Real.exp (-θ N) * v n₀ =
          Real.exp (-θ N) * (Real.exp (-∑ n ∈ Finset.Ico n₀ N, θ n) * v n₀) := by ring
      rw [h8]
      linarith
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hv n), fun ε hε => ?_⟩
  obtain ⟨n₀, hn₀, h2⟩ : ∃ n₀ ≥ m, ∀ N, n₀ ≤ N → ∑ n ∈ Finset.Ico n₀ N, c n < ε / 2 := by
    obtain ⟨n₁, h3⟩ := ((tendsto_sum_nat_add c).eventually_lt_const (half_pos hε)).exists_forall_of_atTop
    refine ⟨max m n₁, le_max_left _ _, fun N hN => lt_of_le_of_lt ?_ (h3 _ (le_max_right m n₁))⟩
    rw [Finset.sum_Ico_eq_sum_range]
    have h4 : Summable fun k => c (k + max m n₁) := (summable_nat_add_iff _).2 hs
    refine (le_of_eq (Finset.sum_congr rfl fun k _ => by rw [add_comm])).trans
      (h4.sum_le_tsum (Finset.range (N - max m n₁)) fun k _ => hc _)
  have h3 : Tendsto (fun N => Real.exp (-∑ n ∈ Finset.Ico n₀ N, θ n) * v n₀) atTop (𝓝 (0 * v n₀)) := by
    refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)).mul_const _
    refine (tendsto_atTop_add_const_right _ (-∑ n ∈ Finset.range n₀, θ n) hd).congr' ?_
    filter_upwards [eventually_ge_atTop n₀] with N hN
    rw [Finset.sum_Ico_eq_sub _ hN]
    ring
  rw [zero_mul] at h3
  filter_upwards [h3.eventually_lt_const (half_pos hε), eventually_ge_atTop n₀] with N h4 h5
  linarith [h1 n₀ hn₀ N h5, h2 N h5]

/-! ### The levels -/

section Phi

variable {X : Type u} [TopologicalSpace X] {Z : Set X} {o ω : X} {sc : Scheme X Z o ω} {mp : ∀ n, Maps (sc.b n)}
  {Sig : Set ℂ} {ζ : ℕ → ℂ} {R : Run (sysOf sc mp) Sig ζ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (e : Emt R.tw H)

/-- The projection of `E_n` that belongs to `v ∈ L_n`. -/
noncomputable def sp (R : Run (sysOf sc mp) Sig ζ) (n : ℕ) (s : Bool) (v : KX (sc.V n)) :
    (R.st n).lv.E →L[ℂ] (R.st n).lv.E := selProj (R.st n).lv.lev s v

theorem norm_sp_le (n : ℕ) (s : Bool) (v : KX (sc.V n)) (x : (R.st n).lv.E) : ‖sp R n s v x‖ ≤ ‖x‖ :=
  norm_selProj_le _ _ _

theorem sp_idem (n : ℕ) (s : Bool) (v : KX (sc.V n)) (x : (R.st n).lv.E) : sp R n s v (sp R n s v x) = sp R n s v x :=
  selProj_of_mem _ (selProj_mem _ _ _)

theorem inner_sp (n : ℕ) (s : Bool) (v : KX (sc.V n)) (x y : (R.st n).lv.E) :
    inner ℂ (sp R n s v x) y = inner ℂ x (sp R n s v y) := inner_selProj _ s v x y

theorem norm_sq_sp (n : ℕ) (s : Bool) (v : KX (sc.V n)) (x : (R.st n).lv.E) :
    ‖sp R n s v x‖ ^ 2 = (inner ℂ (sp R n s v x) x : ℂ).re := by
  rw [← sp_idem, inner_sp, inner_self_eq_norm_sq_to_K, sp_idem]
  norm_cast

theorem sp_bot (n : ℕ) (s : Bool) (x : (R.st n).lv.E) : sp R n s kbot x = 0 := by
  refine selProj_eq_zero _ fun g hg => ?_
  have h1 : g = 0 := by
    have h2 : (∑ p, (R.st n).lv.lev.pr p) g = g := by
      rw [(R.st n).lv.lev.sum_pr]
      rfl
    rw [← h2, sum_apply]
    exact Finset.sum_eq_zero fun p _ => hg p (not_sel_bot _ p)
  rw [h1, inner_zero_right]

theorem sp_top (n : ℕ) (s : Bool) (x : (R.st n).lv.E) : sp R n s ktop x = x :=
  selProj_of_mem _ fun p hp => absurd (sel_top s p) hp

/-- **One level.** -/
theorem one_level (n : ℕ) (s : Bool) (z : KX (sc.V (n + 1))) (x : (R.st n).lv.E) :
    ‖sp R (n + 1) s z (R.J n x) - (R.sp n).V (cp fun i => sp R n (sgn n) ((mp n).φ i.2 z) x)‖ ≤ 2 * R.lam n * ‖x‖ := by
  obtain ⟨⟨y, hy, h1⟩, y', hy', h2⟩ := (R.sp n).proj x z
  set x' := (R.sp n).V (cp fun i => sp R n (sgn n) ((mp n).φ i.2 z) x) with hx'
  set x'' := (R.sp n).V (cp fun i => x - sp R n (sgn n) ((mp n).φ i.2 z) x) with hx''
  have h3 : R.J n x = x' + x'' := by
    have h4 : x'' = R.J n x - x' := by
      rw [hx'', ← cp_sub, map_sub]
      rfl
    rw [h4]
    abel
  set Q := sp R (n + 1) s z with hQ
  have h5 : Q y = y := selProj_of_mem _ (lower_le_sel _ s z hy)
  have h6 : Q y' = 0 := selProj_eq_zero _ fun g hg => hy' g (sel_le_upper _ s z hg)
  have h7 : Q (R.J n x) - x' = Q (x'' - y') - ((x' - y) - Q (x' - y)) := by
    rw [h3, map_add, map_sub, map_sub, h5, h6]
    abel
  rw [h7]
  refine (norm_sub_le _ _).trans ?_
  have h8 : ‖Q (x'' - y')‖ ≤ R.lam n * ‖x‖ := (norm_selProj_le (s := s) (R.st (n + 1)).lv.lev z (x'' - y')).trans h2
  have h9 : ‖(x' - y) - Q (x' - y)‖ ≤ R.lam n * ‖x‖ :=
    (norm_sub_selProj_le (s := s) (R.st (n + 1)).lv.lev z (x' - y)).trans h1
  linarith

/-- The mean of the projections with the weights `b_z`. -/
noncomputable def yy (R : Run (sysOf sc mp) Sig ζ) (n : ℕ) (z : KX (sc.V (n + 1))) (x : (R.st n).lv.E) :
    (R.st n).lv.E :=
  ∑ v, ((sc.b n z v : ℝ) : ℂ) • sp R n (sgn n) v x

/-- The means over the copies. -/
theorem mean_copies {E : Type*} [AddCommGroup E] [Module ℂ E] {A : Type} [Fintype A] (g : A → E) :
    ((Fintype.card (Bool × A) : ℝ) : ℂ)⁻¹ • ∑ i : Bool × A, g i.2 = ((Fintype.card A : ℝ) : ℂ)⁻¹ • ∑ α, g α := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool, ← two_smul ℂ, smul_smul]
  push_cast
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ two_ne_zero, one_mul]

/-- **The projection to `E_n`.** -/
theorem mean_level (n : ℕ) (s : Bool) (z : KX (sc.V (n + 1))) (x : (R.st n).lv.E) :
    ‖pj e n (io e (n + 1) (sp R (n + 1) s z (R.J n x))) - yy R n z x‖ ≤ 2 * R.lam n * ‖x‖ := by
  have h1 : pj e n (io e (n + 1) ((R.sp n).V (cp fun i => sp R n (sgn n) ((mp n).φ i.2 z) x))) = yy R n z x := by
    refine ext_inner_left ℂ fun u => ?_
    have h2 : (inner ℂ u (pj e n (io e (n + 1) ((R.sp n).V (cp fun i => sp R n (sgn n) ((mp n).φ i.2 z) x)))) : ℂ) =
        inner ℂ (cp fun _ : Bool × (mp n).A => u)
          (cp fun i : Bool × (mp n).A => sp R n (sgn n) ((mp n).φ i.2 z) x) := by
      rw [inner_pj, ← io_J, (io e (n + 1)).inner_map_map]
      exact (R.sp n).V.inner_map_map _ _
    rw [h2, inner_cp, ← inner_sum, ← inner_smul_right]
    refine congrArg _ ?_
    exact (mean_copies fun α => sp R n (sgn n) ((mp n).φ α z) x).trans ((mp n).mean1 z fun v => sp R n (sgn n) v x)
  rw [← h1, ← map_sub, ← map_sub]
  refine (norm_pj_le e n _).trans ?_
  rw [(io e (n + 1)).norm_map]
  exact one_level n s z x

/-- **The inner products.** -/
theorem gram_level (n : ℕ) (s : Bool) {z z' : KX (sc.V (n + 1))} (hz : z ≠ z') (x : (R.st n).lv.E) :
    ‖(inner ℂ (sp R (n + 1) s z (R.J n x)) (sp R (n + 1) s z' (R.J n x)) : ℂ) - inner ℂ (yy R n z x) (yy R n z' x)‖ ≤
      4 * R.lam n * ‖x‖ ^ 2 := by
  obtain ⟨f, hf⟩ : ∃ f : KX (sc.V (n + 1)) → Bool × (mp n).A → (R.st n).lv.E,
      f = fun z i => sp R n (sgn n) ((mp n).φ i.2 z) x := ⟨_, rfl⟩
  have h1 : (inner ℂ ((R.sp n).V (cp (f z))) ((R.sp n).V (cp (f z'))) : ℂ) = inner ℂ (yy R n z x) (yy R n z' x) := by
    rw [(R.sp n).V.inner_map_map]
    refine (inner_cp (f z) (f z')).trans ?_
    rw [← smul_eq_mul, hf]
    refine (mean_copies fun α => (inner ℂ (sp R n (sgn n) ((mp n).φ α z) x)
      (sp R n (sgn n) ((mp n).φ α z') x) : ℂ)).trans ?_
    rw [smul_eq_mul]
    refine ((mp n).mean2 hz fun v v' => inner ℂ (sp R n (sgn n) v x) (sp R n (sgn n) v' x)).trans ?_
    unfold yy
    rw [sum_inner]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring
  have h2 : ∀ z, ‖sp R (n + 1) s z (R.J n x) - (R.sp n).V (cp (f z))‖ ≤ 2 * R.lam n * ‖x‖ := fun z => by
    rw [hf]
    exact one_level n s z x
  have h3 : ‖sp R (n + 1) s z (R.J n x)‖ ≤ ‖x‖ := (norm_sp_le _ _ _ _).trans ((R.J n).norm_map x).le
  have h4 : ‖(R.sp n).V (cp (f z'))‖ ≤ ‖x‖ := by
    rw [(R.sp n).V.norm_map]
    refine norm_cp_le (norm_nonneg x) fun i => ?_
    rw [hf]
    exact norm_sp_le _ _ _ _
  rw [← h1]
  have h5 : (inner ℂ (sp R (n + 1) s z (R.J n x)) (sp R (n + 1) s z' (R.J n x)) : ℂ) -
      inner ℂ ((R.sp n).V (cp (f z))) ((R.sp n).V (cp (f z'))) =
      inner ℂ (sp R (n + 1) s z (R.J n x)) (sp R (n + 1) s z' (R.J n x) - (R.sp n).V (cp (f z'))) +
        inner ℂ (sp R (n + 1) s z (R.J n x) - (R.sp n).V (cp (f z))) ((R.sp n).V (cp (f z'))) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [h5]
  have h6 := (norm_inner_le_norm (𝕜 := ℂ) (sp R (n + 1) s z (R.J n x)) (sp R (n + 1) s z' (R.J n x) -
    (R.sp n).V (cp (f z')))).trans (mul_le_mul h3 (h2 z') (norm_nonneg _) (norm_nonneg _))
  have h7 := (norm_inner_le_norm (𝕜 := ℂ) (sp R (n + 1) s z (R.J n x) - (R.sp n).V (cp (f z)))
    ((R.sp n).V (cp (f z')))).trans
    (mul_le_mul (h2 z) h4 (norm_nonneg _) ((norm_nonneg _).trans (h2 z)))
  refine (norm_add_le _ _).trans ((add_le_add h6 h7).trans (le_of_eq ?_))
  ring

/-! ### The operators `ph n y` -/

/-- The mean of the projections with the weights `ν_n(y)`, on `E_n`. -/
noncomputable def qh (R : Run (sysOf sc mp) Sig ζ) (n : ℕ) (y : X) : (R.st n).lv.E →L[ℂ] (R.st n).lv.E :=
  ∑ v, ((sc.ν n y v : ℝ) : ℂ) • sp R n (sgn n) v

theorem qh_apply (n : ℕ) (y : X) (x : (R.st n).lv.E) :
    qh R n y x = ∑ v, ((sc.ν n y v : ℝ) : ℂ) • sp R n (sgn n) v x := by
  unfold qh
  rw [sum_apply]
  rfl

theorem norm_qh_le (n : ℕ) (y : X) (x : (R.st n).lv.E) : ‖qh R n y x‖ ≤ ‖x‖ := by
  rw [qh_apply]
  exact norm_convex_le (sc.ν_prob n y) fun v => norm_sp_le n _ v x

theorem inner_qh (n : ℕ) (y : X) (x w : (R.st n).lv.E) : inner ℂ (qh R n y x) w = inner ℂ x (qh R n y w) := by
  rw [qh_apply, qh_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_sp]

/-- `∑_v ν(v) ‖p_v x‖² = ⟨qh x, x⟩`. -/
theorem sum_norm_sq (n : ℕ) (y : X) (x : (R.st n).lv.E) :
    ∑ v, sc.ν n y v * ‖sp R n (sgn n) v x‖ ^ 2 = (inner ℂ (qh R n y x) x : ℂ).re := by
  rw [qh_apply, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, norm_sq_sp]

theorem norm_sq_qh_le (n : ℕ) (y : X) (x : (R.st n).lv.E) : ‖qh R n y x‖ ^ 2 ≤ (inner ℂ (qh R n y x) x : ℂ).re := by
  obtain ⟨q, hq⟩ : ∃ q, q = qh R n y x := ⟨_, rfl⟩
  have h1 : 0 ≤ ∑ v, sc.ν n y v * ‖sp R n (sgn n) v x - q‖ ^ 2 :=
    Finset.sum_nonneg fun v _ => mul_nonneg ((sc.ν_prob n y).nonneg v) (sq_nonneg _)
  have h2 : ∑ v, sc.ν n y v * (inner ℂ (sp R n (sgn n) v x) q : ℂ).re = ‖q‖ ^ 2 := by
    have h3 : (inner ℂ q q : ℂ).re = ‖q‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← h3]
    nth_rw 2 [hq]
    rw [qh_apply, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  have h3 : ∑ v, sc.ν n y v * ‖sp R n (sgn n) v x - q‖ ^ 2 = ∑ v, sc.ν n y v * ‖sp R n (sgn n) v x‖ ^ 2 - ‖q‖ ^ 2 := by
    have h4 : ∀ v, sc.ν n y v * ‖sp R n (sgn n) v x - q‖ ^ 2 = sc.ν n y v * ‖sp R n (sgn n) v x‖ ^ 2 -
        2 * (sc.ν n y v * (inner ℂ (sp R n (sgn n) v x) q : ℂ).re) + sc.ν n y v * ‖q‖ ^ 2 := fun v => by
      rw [norm_sub_sq (𝕜 := ℂ)]
      change sc.ν n y v * (_ - 2 * (inner ℂ (sp R n (sgn n) v x) q : ℂ).re + _) = _
      ring
    rw [Finset.sum_congr rfl fun v _ => h4 v, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2,
      ← Finset.sum_mul, (sc.ν_prob n y).sum]
    ring
  rw [← hq]
  rw [h3, sum_norm_sq, ← hq] at h1
  linarith

/-- The error of the step `n`. -/
noncomputable def er (R : Run (sysOf sc mp) Sig ζ) (n : ℕ) : ℝ := 2 * R.lam n + sc.η n

theorem er_nonneg (n : ℕ) : 0 ≤ er R n := add_nonneg (mul_nonneg zero_le_two (R.lam_pos n).le) (sc.η_nonneg n)

theorem summable_er : Summable (er R) := (R.summable_lam.mul_left 2).add sc.η_sum

/-- **One step.** -/
theorem step_qh (n : ℕ) (y : X) (x : (R.st n).lv.E) :
    ‖pj e n (io e (n + 1) (qh R (n + 1) y (R.J n x))) - qh R n y x‖ ≤ er R n * ‖x‖ := by
  have h1 : pj e n (io e (n + 1) (qh R (n + 1) y (R.J n x))) - ∑ z, ((sc.ν (n + 1) y z : ℝ) : ℂ) • yy R n z x =
      ∑ z, ((sc.ν (n + 1) y z : ℝ) : ℂ) •
        (pj e n (io e (n + 1) (sp R (n + 1) (sgn (n + 1)) z (R.J n x))) - yy R n z x) := by
    rw [qh_apply, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, map_smul, smul_sub]
  have h2 : ∑ z, ((sc.ν (n + 1) y z : ℝ) : ℂ) • yy R n z x - qh R n y x =
      ∑ v, (((∑ z, sc.ν (n + 1) y z * sc.b n z v - sc.ν n y v : ℝ)) : ℂ) • sp R n (sgn n) v x := by
    unfold yy
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm, qh_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_sum, Finset.sum_smul]
    refine congrArg (· - _) (Finset.sum_congr rfl fun z _ => ?_)
    rw [smul_smul, Complex.ofReal_mul]
  have h3 := norm_convex_le (sc.ν_prob (n + 1) y) fun z => mean_level e n (sgn (n + 1)) z x
  rw [← h1] at h3
  have h4 := (norm_sum_smul_le (fun v => ∑ z, sc.ν (n + 1) y z * sc.b n z v - sc.ν n y v) (fun v => sp R n (sgn n) v x)
    fun v => norm_sp_le n _ v x).trans (mul_le_mul_of_nonneg_right (sc.t1 n y) (norm_nonneg x))
  rw [← h2] at h4
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h3 h4).trans (le_of_eq ?_))
  unfold er
  ring

/-- The operator on `H`. -/
noncomputable def ph (n : ℕ) (y : X) : H →L[ℂ] H := (io e n).toContinuousLinearMap ∘L qh R n y ∘L pj e n

theorem ph_apply (n : ℕ) (y : X) (w : H) : ph e n y w = io e n (qh R n y (pj e n w)) := rfl

theorem ph_io (n : ℕ) (y : X) (x : (R.st n).lv.E) : ph e n y (io e n x) = io e n (qh R n y x) := by rw [ph_apply, pj_io]

theorem norm_ph_le (n : ℕ) (y : X) (w : H) : ‖ph e n y w‖ ≤ ‖w‖ := by
  rw [ph_apply, (io e n).norm_map]
  exact (norm_qh_le n y _).trans (norm_pj_le e n w)

theorem norm_sq_ph_le (n : ℕ) (y : X) (w : H) : ‖ph e n y w‖ ^ 2 ≤ (inner ℂ (ph e n y w) w : ℂ).re := by
  rw [ph_apply, (io e n).norm_map, ← inner_pj]
  exact norm_sq_qh_le n y _

theorem inner_ph (n : ℕ) (y : X) (x w : H) : inner ℂ (ph e n y x) w = inner ℂ x (ph e n y w) := by
  rw [ph_apply, ph_apply, ← inner_pj, inner_qh, inner_pj']

/-- **Several steps.** -/
theorem far_ph {n N : ℕ} (h : n ≤ N) (y : X) (x : (R.st n).lv.E) :
    ‖pj e n (ph e N y (io e n x)) - qh R n y x‖ ≤ (∑ k ∈ Finset.Ico n N, er R k) * ‖x‖ := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [ph_io, pj_io, sub_self, norm_zero, Finset.Ico_self, Finset.sum_empty, zero_mul]
  | succ N h ih =>
    obtain ⟨x', hx⟩ := exists_lift e h x
    have h1 : ‖x'‖ = ‖x‖ := by rw [← (io e N).norm_map, hx, (io e n).norm_map]
    have h2 := step_qh e N y x'
    rw [h1] at h2
    have h3 : pj e n (ph e (N + 1) y (io e n x)) - pj e n (ph e N y (io e n x)) =
        pj e n (io e N (pj e N (io e (N + 1) (qh R (N + 1) y (R.J N x'))) - qh R N y x')) := by
      rw [map_sub, map_sub, pj_pj e h, ← hx, ph_io, ← io_J, ph_io]
    have h4 : ‖pj e n (ph e (N + 1) y (io e n x)) - pj e n (ph e N y (io e n x))‖ ≤ er R N * ‖x‖ := by
      rw [h3]
      refine (norm_pj_le e n _).trans ?_
      rw [(io e N).norm_map]
      exact h2
    rw [Finset.sum_Ico_succ_top h]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h4 ih).trans (le_of_eq (by ring)))

/-- The sum of the errors from `n` on. -/
noncomputable def tl (R : Run (sysOf sc mp) Sig ζ) (n : ℕ) : ℝ := ∑' k, er R (k + n)

theorem sum_le_tl (n N : ℕ) : ∑ k ∈ Finset.Ico n N, er R k ≤ tl R n := by
  rw [Finset.sum_Ico_eq_sum_range]
  refine (le_of_eq (Finset.sum_congr rfl fun k _ => by rw [add_comm])).trans
    (((summable_nat_add_iff n).2 summable_er).sum_le_tsum (Finset.range (N - n)) fun k _ => er_nonneg _)

theorem tl_nonneg (n : ℕ) : 0 ≤ tl R n := tsum_nonneg fun _ => er_nonneg _

theorem tendsto_tl : Tendsto (tl R) atTop (𝓝 0) := tendsto_sum_nat_add (er R)

theorem far_ph' {n N : ℕ} (h : n ≤ N) (y : X) (x : (R.st n).lv.E) :
    ‖pj e n (ph e N y (io e n x)) - qh R n y x‖ ≤ tl R n * ‖x‖ :=
  (far_ph e h y x).trans (mul_le_mul_of_nonneg_right (sum_le_tl n N) (norm_nonneg x))

/-- **The differences.** -/
theorem norm_sq_sub_ph {n N : ℕ} (h : n ≤ N) (y : X) (x : (R.st n).lv.E) :
    ‖ph e N y (io e n x) - ph e n y (io e n x)‖ ^ 2 ≤
      ‖ph e N y (io e n x)‖ ^ 2 - ‖ph e n y (io e n x)‖ ^ 2 + 2 * (tl R n * ‖x‖ ^ 2) := by
  obtain ⟨q, hq⟩ : ∃ q, q = qh R n y x := ⟨_, rfl⟩
  have h1 : (inner ℂ (ph e N y (io e n x)) (ph e n y (io e n x)) : ℂ) = inner ℂ (pj e n (ph e N y (io e n x)) - q) q +
      inner ℂ q q := by rw [ph_io, ← inner_pj', ← hq, ← inner_add_left, sub_add_cancel]
  have h2 : ‖(inner ℂ (pj e n (ph e N y (io e n x)) - q) q : ℂ)‖ ≤ tl R n * ‖x‖ ^ 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h3 := far_ph' e h y x
    rw [← hq] at h3
    have h4 : ‖q‖ ≤ ‖x‖ := hq ▸ norm_qh_le n y x
    refine (mul_le_mul h3 h4 (norm_nonneg _) (mul_nonneg (tl_nonneg n) (norm_nonneg x))).trans (le_of_eq ?_)
    ring
  have h3 : (inner ℂ q q : ℂ).re = ‖ph e n y (io e n x)‖ ^ 2 := by
    rw [ph_io, (io e n).norm_map, ← hq, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h4 := (abs_le.1 (Complex.abs_re_le_norm (inner ℂ (pj e n (ph e N y (io e n x)) - q) q : ℂ))).1
  have h5 := norm_sub_sq (𝕜 := ℂ) (ph e N y (io e n x)) (ph e n y (io e n x))
  have h6 : RCLike.re (inner ℂ (ph e N y (io e n x)) (ph e n y (io e n x)) : ℂ) =
      (inner ℂ (pj e n (ph e N y (io e n x)) - q) q : ℂ).re + (inner ℂ q q : ℂ).re := by
    rw [h1]
    exact Complex.add_re _ _
  rw [h6] at h5
  linarith

/-- **Convergence.** -/
theorem cauchy_ph (y : X) (w : H) : CauchySeq fun n => ph e n y w := by
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨m, -, x, hx⟩ := exists_near e w (show 0 < ε / 4 by linarith) 0
  obtain ⟨W, hW⟩ : ∃ W, W = io e m x := ⟨_, rfl⟩
  have h1 : ∀ n N, m ≤ n → n ≤ N → ‖ph e N y W - ph e n y W‖ ^ 2 ≤
      ‖ph e N y W‖ ^ 2 - ‖ph e n y W‖ ^ 2 + 2 * (tl R n * ‖W‖ ^ 2) := fun n N hn hN => by
    obtain ⟨x', hx'⟩ := exists_lift e hn x
    have h2 := norm_sq_sub_ph e hN y x'
    rw [hx', ← hW] at h2
    have h3 : ‖x'‖ = ‖W‖ := by rw [hW, ← hx', (io e n).norm_map]
    rwa [h3] at h2
  have hc : Tendsto (fun n => 2 * (tl R n * ‖W‖ ^ 2)) atTop (𝓝 0) := by
    have h2 := (tendsto_tl (R := R).mul_const (‖W‖ ^ 2)).const_mul 2
    rwa [zero_mul, mul_zero] at h2
  have hδ : 0 < (ε / 4) ^ 2 / 2 := by positivity
  obtain ⟨M, hM, h2⟩ := almost_mono (a := fun n => ‖ph e n y W‖ ^ 2) (m := m) (B := ‖W‖ ^ 2)
    (fun n => pow_le_pow_left₀ (norm_nonneg _) (norm_ph_le e n y W) 2)
    (fun n N hn hN => by linarith [h1 n N hn hN, sq_nonneg ‖ph e N y W - ph e n y W‖]) hc hδ
  obtain ⟨M', hM'⟩ := (hc.eventually_lt_const hδ).exists_forall_of_atTop
  refine ⟨max M M', fun N hN => ?_⟩
  have h3 := h1 _ N (hM.trans (le_max_left M M')) hN
  have h4 := h2 _ N (le_max_left M M') hN
  have h5 := hM' _ (le_max_right M M')
  have h6 : ‖ph e N y W - ph e (max M M') y W‖ < ε / 4 := by
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 ?_
    linarith
  have h7 : ∀ n, dist (ph e n y w) (ph e n y W) < ε / 4 := fun n => by
    rw [dist_eq_norm, ← map_sub]
    refine (norm_ph_le e n y _).trans_lt ?_
    rw [norm_sub_rev, hW]
    exact hx
  have h8 := dist_triangle4 (ph e N y w) (ph e N y W) (ph e (max M M') y W) (ph e (max M M') y w)
  rw [dist_comm (ph e (max M M') y W), dist_eq_norm (ph e N y W)] at h8
  linarith [h7 N, h7 (max M M')]

theorem exists_Phi (y : X) : ∃ P : H →L[ℂ] H, ∀ w, Tendsto (fun n => ph e n y w) atTop (𝓝 (P w)) := by
  choose g hg using fun w => cauchySeq_tendsto_of_complete (cauchy_ph e y w)
  exact ⟨continuousLinearMapOfTendsto (fun n => ph e n y) (f := g) (tendsto_pi_nhds.2 hg), hg⟩

/-- **The operator `Φ(y)`.** -/
noncomputable def Phi (y : X) : H →L[ℂ] H := (exists_Phi e y).choose

theorem tendsto_ph (y : X) (w : H) : Tendsto (fun n => ph e n y w) atTop (𝓝 (Phi e y w)) :=
  (exists_Phi e y).choose_spec w

theorem norm_Phi_le (y : X) (w : H) : ‖Phi e y w‖ ≤ ‖w‖ :=
  le_of_tendsto (tendsto_ph e y w).norm (Eventually.of_forall fun n => norm_ph_le e n y w)

theorem norm_sq_Phi_le (y : X) (w : H) : ‖Phi e y w‖ ^ 2 ≤ (inner ℂ (Phi e y w) w : ℂ).re :=
  le_of_tendsto_of_tendsto' ((tendsto_ph e y w).norm.pow 2)
    ((Complex.continuous_re.tendsto _).comp ((tendsto_ph e y w).inner tendsto_const_nhds))
    fun n => norm_sq_ph_le e n y w

theorem inner_Phi (y : X) (x w : H) : inner ℂ (Phi e y x) w = inner ℂ x (Phi e y w) :=
  tendsto_nhds_unique ((tendsto_ph e y x).inner tendsto_const_nhds)
    (((tendsto_const_nhds (x := x)).inner (tendsto_ph e y w)).congr fun n => (inner_ph e n y x w).symm)

/-- The projection of `Φ(y)x` to `E_n`, for `x ∈ E_n`. -/
theorem far_Phi (n : ℕ) (y : X) (x : (R.st n).lv.E) : ‖pj e n (Phi e y (io e n x)) - qh R n y x‖ ≤ tl R n * ‖x‖ := by
  refine le_of_tendsto ((((pj e n).continuous.tendsto _).comp (tendsto_ph e y (io e n x))).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  exact far_ph' e hN y x

/-- **Weak continuity.** -/
theorem continuous_Phi (x w : H) : Continuous fun y => (inner ℂ (Phi e y x) w : ℂ) := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, h1⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨C, hC⟩ : ∃ C, C = ‖x‖ + ‖w‖ + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  obtain ⟨δ, hδ, hδ1, h2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ * (2 * C + C ^ 2) < ε := by
    refine ⟨min 1 (ε / (2 * (2 * C + C ^ 2))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have h3 : 0 < ε * (2 * C + C ^ 2) := by positivity
    linarith
  obtain ⟨N, hN⟩ := (tendsto_tl (R := R).eventually_lt_const hδ).exists_forall_of_atTop
  obtain ⟨n₁, h3, x₁, hx₁⟩ := exists_near e x hδ N
  obtain ⟨n, h4, w', hw⟩ := exists_near e w hδ n₁
  obtain ⟨x', hx⟩ := exists_lift e h4 x₁
  rw [← hx] at hx₁
  refine ⟨fun y => inner ℂ (qh R n y x') w', ?_, fun y => h1 ?_⟩
  · simp only [qh_apply, sum_inner, inner_smul_left, Complex.conj_ofReal]
    exact continuous_finsetSum _ fun v _ => (Complex.continuous_ofReal.comp (sc.ν_cont n v)).mul continuous_const
  · have hxn : ‖x'‖ ≤ C := by
      rw [← (io e n).norm_map, hC]
      have h5 := norm_le_norm_add_norm_sub' (io e n x') x
      linarith [norm_nonneg w, norm_sub_rev x (io e n x')]
    have hwn : ‖w'‖ ≤ C := by
      rw [← (io e n).norm_map, hC]
      have h5 := norm_le_norm_add_norm_sub' (io e n w') w
      linarith [norm_nonneg x, norm_sub_rev w (io e n w')]
    have h5 : (inner ℂ (Phi e y x) w : ℂ) - inner ℂ (qh R n y x') w' = inner ℂ (Phi e y (x - io e n x')) w +
        inner ℂ (Phi e y (io e n x')) (w - io e n w') + inner ℂ (pj e n (Phi e y (io e n x')) - qh R n y x') w' := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_left, inner_pj']
      ring
    rw [dist_eq_norm, h5]
    have h6 : ‖(inner ℂ (Phi e y (x - io e n x')) w : ℂ)‖ ≤ δ * C := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul ((norm_Phi_le e y _).trans ?_) ?_ (norm_nonneg _) hδ.le)
      · rw [norm_sub_rev]
        exact hx₁.le
      · rw [hC]
        linarith [norm_nonneg x]
    have h7 : ‖(inner ℂ (Phi e y (io e n x')) (w - io e n w') : ℂ)‖ ≤ C * δ := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul ((norm_Phi_le e y _).trans ?_) ?_ (norm_nonneg _) hC0.le)
      · rw [(io e n).norm_map]
        exact hxn
      · rw [norm_sub_rev]
        exact hw.le
    have h8 : ‖(inner ℂ (pj e n (Phi e y (io e n x')) - qh R n y x') w' : ℂ)‖ ≤ δ * C * C := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul ((far_Phi e n y x').trans ?_) hwn (norm_nonneg _)
        (by positivity))
      exact mul_le_mul (hN n (h3.trans h4)).le hxn (norm_nonneg _) hδ.le
    refine ((norm_add₃_le).trans (add_le_add (add_le_add h6 h7) h8)).trans_lt (lt_of_le_of_lt (le_of_eq ?_) h2)
    ring

theorem Phi_o : Phi e o = 0 := ContinuousLinearMap.ext fun w => by
  refine tendsto_nhds_unique (tendsto_ph e o w) (tendsto_const_nhds.congr fun n => ?_)
  rw [ph_apply, qh_apply, sc.ν_o, Finset.sum_eq_zero, map_zero]
  · rfl
  · intro v _
    by_cases hv : v = kbot
    · rw [hv, sp_bot, smul_zero]
    · rw [dir_ne hv, Complex.ofReal_zero, zero_smul]

theorem Phi_ω : Phi e ω = 1 := ContinuousLinearMap.ext fun w => by
  have h1 : Tendsto (fun n => io e n (pj e n w)) atTop (𝓝 w) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨m, -, x, hx⟩ := exists_near e w (half_pos hε) 0
    refine ⟨m, fun n hn => ?_⟩
    obtain ⟨x', hx'⟩ := exists_lift e hn x
    rw [← hx'] at hx
    have h2 : io e n (pj e n w) - w = io e n (pj e n (w - io e n x')) + (io e n x' - w) := by
      rw [map_sub, map_sub, pj_io]
      abel
    rw [dist_eq_norm, h2]
    refine (norm_add_le _ _).trans_lt ?_
    rw [(io e n).norm_map]
    have h3 := norm_pj_le e n (w - io e n x')
    rw [norm_sub_rev] at h3
    linarith
  refine tendsto_nhds_unique (tendsto_ph e ω w) (h1.congr fun n => ?_)
  rw [ph_apply, qh_apply, sc.ν_ω, Finset.sum_eq_single ktop (fun v _ hv => by
    rw [dir_ne hv, Complex.ofReal_zero, zero_smul]) fun h => absurd (Finset.mem_univ _) h, dir_self, Complex.ofReal_one,
    one_smul, sp_top]

/-- **Mixtures.** -/
theorem Phi_mix {y : X} {m k : ℕ} {u : Fin k → X} {c : Fin k → ℝ}
    (h : ∀ n ≥ m, sc.ν n y = fun v => ∑ i, c i * sc.ν n (u i) v) : Phi e y = ∑ i, (c i : ℂ) • Phi e (u i) :=
  ContinuousLinearMap.ext fun w => by
    have h1 : Tendsto (fun n => ∑ i, (c i : ℂ) • ph e n (u i) w) atTop (𝓝 ((∑ i, (c i : ℂ) • Phi e (u i)) w)) := by
      rw [sum_apply]
      exact tendsto_finsetSum _ fun i _ => (tendsto_ph e (u i) w).const_smul (c i : ℂ)
    refine tendsto_nhds_unique (tendsto_ph e y w) (h1.congr' ?_)
    filter_upwards [eventually_ge_atTop m] with n hn
    simp only [ph_apply, qh_apply, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [h n hn, Complex.ofReal_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, Complex.ofReal_mul]

/-! ### Projections -/

/-- **The inequality for `v_n`.** -/
theorem var_le (n : ℕ) (a : X) (x : (R.st n).lv.E) {N : Prop}
    (hN : N → ∀ z, 0 < sc.ν (n + 1) a z → ell1 Finset.univ (fun v => sc.b n z v - sc.ν n a v) ≤ sc.η n) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθN : ¬ N → θ = 0) (hθ : N → θ ≤ ∑ z, sc.ν (n + 1) a z ^ 2) :
    (inner ℂ (ph e (n + 1) a (io e n x)) (io e n x) : ℂ).re - ‖ph e (n + 1) a (io e n x)‖ ^ 2 ≤
      (1 - θ) * ((inner ℂ (ph e n a (io e n x)) (io e n x) : ℂ).re - ‖ph e n a (io e n x)‖ ^ 2) +
        3 * (er R n * ‖x‖ ^ 2) := by
  obtain ⟨q, hq⟩ : ∃ q, q = qh R n a x := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = pj e n (ph e (n + 1) a (io e n x)) := ⟨_, rfl⟩
  have hqx : ‖q‖ ≤ ‖x‖ := hq ▸ norm_qh_le n a x
  have h0 : 0 ≤ er R n * ‖x‖ := mul_nonneg (er_nonneg n) (norm_nonneg x)
  have h1 : ‖P - q‖ ≤ er R n * ‖x‖ := by
    have h2 := far_ph e n.le_succ a x
    rwa [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add, ← hP, ← hq] at h2
  have hα : (inner ℂ (ph e n a (io e n x)) (io e n x) : ℂ).re = (inner ℂ q x : ℂ).re := by
    rw [ph_io, (io e n).inner_map_map, hq]
  have hβ : ‖ph e n a (io e n x)‖ = ‖q‖ := by rw [ph_io, (io e n).norm_map, hq]
  -- the first term
  have h2 : (inner ℂ (ph e (n + 1) a (io e n x)) (io e n x) : ℂ).re ≤ (inner ℂ q x : ℂ).re + er R n * ‖x‖ ^ 2 := by
    have h3 : (inner ℂ (ph e (n + 1) a (io e n x)) (io e n x) : ℂ) = inner ℂ (P - q) x + inner ℂ q x := by
      rw [← inner_pj', ← hP, ← inner_add_left, sub_add_cancel]
    rw [h3, Complex.add_re]
    have h4 := (Complex.re_le_norm (inner ℂ (P - q) x : ℂ)).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg x)))
    have h5 : er R n * ‖x‖ * ‖x‖ = er R n * ‖x‖ ^ 2 := by ring
    linarith
  rw [hα, hβ]
  by_cases hN' : N
  swap
  · -- the general estimate
    rw [hθN hN']
    have h3 : ‖q‖ - er R n * ‖x‖ ≤ ‖ph e (n + 1) a (io e n x)‖ := by
      have h4 := norm_pj_le e n (ph e (n + 1) a (io e n x))
      rw [← hP] at h4
      have h5 := norm_le_norm_add_norm_sub' q P
      rw [norm_sub_rev] at h5
      linarith
    have h4 : ‖q‖ ^ 2 - 2 * (er R n * ‖x‖ ^ 2) ≤ ‖ph e (n + 1) a (io e n x)‖ ^ 2 := by
      have h5 : ‖q‖ * (er R n * ‖x‖) ≤ er R n * ‖x‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right hqx h0).trans (le_of_eq (by ring))
      rcases le_or_gt 0 (‖q‖ - er R n * ‖x‖) with h6 | h6
      · have h7 := pow_le_pow_left₀ h6 h3 2
        have h8 := sq_nonneg (er R n * ‖x‖)
        linarith
      · have h7 : ‖q‖ * ‖q‖ ≤ ‖q‖ * (er R n * ‖x‖) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg q)
        have h8 := sq_nonneg ‖ph e (n + 1) a (io e n x)‖
        have h9 : 0 ≤ er R n * ‖x‖ ^ 2 := mul_nonneg (er_nonneg n) (sq_nonneg _)
        linarith
    linarith
  -- the round with a complete change
  have ht := sc.ν_prob (n + 1) a
  obtain ⟨t, ht'⟩ : ∃ t, t = sc.ν (n + 1) a := ⟨_, rfl⟩
  rw [← ht'] at ht
  obtain ⟨f, hf⟩ : ∃ f : KX (sc.V (n + 1)) → (R.st (n + 1)).lv.E, f = fun z => sp R (n + 1) (sgn (n + 1)) z (R.J n x) :=
    ⟨_, rfl⟩
  obtain ⟨al, hal⟩ : ∃ al : ℝ, al = (inner ℂ q x : ℂ).re - er R n * ‖x‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be : ℝ, be = ‖q‖ ^ 2 - 2 * (er R n * ‖x‖ ^ 2) := ⟨_, rfl⟩
  have hη := sc.η_nonneg n
  have hl := (R.lam_pos n).le
  have hx2 := sq_nonneg ‖x‖
  have hy : ∀ z, 0 < t z → ‖yy R n z x - q‖ ≤ sc.η n * ‖x‖ := fun z hz => by
    have h3 : yy R n z x - q = ∑ v, ((sc.b n z v - sc.ν n a v : ℝ) : ℂ) • sp R n (sgn n) v x := by
      rw [hq, qh_apply]
      unfold yy
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by rw [Complex.ofReal_sub, sub_smul]
    rw [h3]
    refine (norm_sum_smul_le (fun v => sc.b n z v - sc.ν n a v) _ fun v => norm_sp_le n _ v x).trans
      (mul_le_mul_of_nonneg_right (hN hN' z (ht' ▸ hz)) (norm_nonneg x))
  have hyn : ∀ z, ‖yy R n z x‖ ≤ ‖x‖ := fun z => norm_convex_le (sc.b_prob n z) fun v => norm_sp_le n _ v x
  have hdiag : ∀ z, 0 < t z → al ≤ (inner ℂ (f z) (f z) : ℂ).re := fun z hz => by
    have h3 : (inner ℂ (f z) (f z) : ℂ).re = (inner ℂ (pj e n (io e (n + 1) (f z)) - yy R n z x) x : ℂ).re +
        (inner ℂ (yy R n z x - q) x : ℂ).re + (inner ℂ q x : ℂ).re := by
      have h4 : (inner ℂ (f z) (f z) : ℂ) = inner ℂ (pj e n (io e (n + 1) (f z))) x := by
        rw [inner_pj', ← io_J e n x, (io e (n + 1)).inner_map_map, hf]
        dsimp only
        rw [inner_sp, sp_idem, ← inner_sp]
      rw [h4, ← Complex.add_re, ← Complex.add_re, ← inner_add_left, ← inner_add_left, sub_add_sub_cancel,
        sub_add_cancel]
    have h4 : ‖pj e n (io e (n + 1) (f z)) - yy R n z x‖ ≤ 2 * R.lam n * ‖x‖ := by
      rw [hf]
      exact mean_level e n (sgn (n + 1)) z x
    have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ)
      (pj e n (io e (n + 1) (f z)) - yy R n z x) x).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg x))))).1
    have h6 := (abs_le.1 ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) (yy R n z x - q) x).trans
      (mul_le_mul_of_nonneg_right (hy z hz) (norm_nonneg x))))).1
    have h7 : er R n * ‖x‖ ^ 2 = 2 * R.lam n * ‖x‖ * ‖x‖ + sc.η n * ‖x‖ * ‖x‖ := by unfold er; ring
    rw [h3, hal]
    linarith
  have hoff : ∀ z z', z ≠ z' → 0 < t z → 0 < t z' → be ≤ (inner ℂ (f z) (f z') : ℂ).re := fun z z' hzz hz hz' => by
    have h3 := gram_level n (sgn (n + 1)) hzz x
    have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h3)).1
    rw [Complex.sub_re] at h4
    have h5 : (inner ℂ (yy R n z x) (yy R n z' x) : ℂ) = inner ℂ (yy R n z x) (yy R n z' x - q) +
        inner ℂ (yy R n z x - q) q + inner ℂ q q := by
      rw [inner_sub_right, inner_sub_left]
      ring
    have h6 := (abs_le.1 ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) (yy R n z x)
      (yy R n z' x - q)).trans (mul_le_mul (hyn z) (hy z' hz') (norm_nonneg _) (norm_nonneg x))))).1
    have h7 := (abs_le.1 ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) (yy R n z x - q) q).trans
      (mul_le_mul (hy z hz) hqx (norm_nonneg _) (mul_nonneg hη (norm_nonneg x)))))).1
    have h8 : (inner ℂ q q : ℂ).re = ‖q‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [h5, Complex.add_re, Complex.add_re, h8] at h4
    have h9 : 2 * (er R n * ‖x‖ ^ 2) = 4 * R.lam n * ‖x‖ ^ 2 + ‖x‖ * (sc.η n * ‖x‖) + sc.η n * ‖x‖ * ‖x‖ := by
      unfold er
      ring
    rw [hbe]
    rw [hf]
    linarith
  -- the square of the norm
  have h3 : ‖ph e (n + 1) a (io e n x)‖ ^ 2 = ∑ z, ∑ z', t z * t z' * (inner ℂ (f z) (f z') : ℂ).re := by
    have h4 : (inner ℂ (qh R (n + 1) a (R.J n x)) (qh R (n + 1) a (R.J n x)) : ℂ).re =
        ‖ph e (n + 1) a (io e n x)‖ ^ 2 := by
      rw [← io_J, ph_io, (io e (n + 1)).norm_map, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← h4, qh_apply, sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, ht', hf]
  obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = ∑ z, t z ^ 2 := ⟨_, rfl⟩
  have h4 : θ' * al + (1 - θ') * be ≤ ‖ph e (n + 1) a (io e n x)‖ ^ 2 := by
    have h5 : ∑ z, ∑ z', t z * t z' * (if z = z' then al else be) = θ' * al + (1 - θ') * be := by
      have h6 : ∀ z, ∑ z', t z * t z' * (if z = z' then al else be) = t z ^ 2 * (al - be) + t z * be := fun z => by
        have h7 : ∀ z', t z * t z' * (if z = z' then al else be) = (if z = z' then t z * t z' * (al - be) else 0) +
            t z * be * t z' := fun z' => by
          split_ifs <;> ring
        rw [Finset.sum_congr rfl fun z' _ => h7 z', Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum, ht.sum]
        simp only [Finset.mem_univ, ite_true]
        ring
      rw [Finset.sum_congr rfl fun z _ => h6 z, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ht.sum,
        ← hθ']
      ring
    rw [h3, ← h5]
    refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => ?_
    rcases (ht.nonneg z).eq_or_lt with h6 | h6
    · rw [← h6, zero_mul, zero_mul, zero_mul]
    rcases (ht.nonneg z').eq_or_lt with h7 | h7
    · rw [← h7, mul_zero, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos h6 h7).le
    split_ifs with h8
    · rw [← h8]
      exact hdiag z h6
    · exact hoff z z' h8 h6 h7
  have h5 : θ' ≤ 1 := by
    rw [hθ', ← ht.sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [pow_two]
    exact mul_le_of_le_one_left (ht.nonneg z) (ht.le_one z)
  have h6 : θ ≤ θ' := by
    rw [hθ', ht']
    exact hθ hN'
  have h7 : 0 ≤ (inner ℂ q x : ℂ).re - ‖q‖ ^ 2 := by
    rw [hq]
    linarith [norm_sq_qh_le n a x]
  have h8 := mul_le_mul_of_nonneg_right h6 h7
  have h9 : 0 ≤ er R n * ‖x‖ ^ 2 := mul_nonneg (er_nonneg n) (sq_nonneg _)
  have h10 := mul_nonneg (show 0 ≤ θ' from hθ0.trans h6) h9
  have h11 : θ' * al + (1 - θ') * be = ‖q‖ ^ 2 + θ' * ((inner ℂ q x : ℂ).re - ‖q‖ ^ 2) + θ' * (er R n * ‖x‖ ^ 2) -
      2 * (er R n * ‖x‖ ^ 2) := by
    rw [hal, hbe]
    ring
  linarith

/-- **`Φ(a)` is a projection** for `a ∈ Z`. -/
theorem Phi_idem {a : X} (ha : a ∈ Z) : Phi e a * Phi e a = Phi e a := by
  obtain ⟨N, h1, θ, h2, h3, h4, h5⟩ := sc.t2 a ha
  have hθ1 : ∀ n, θ n ≤ 1 := fun n => by
    by_cases hn : N n
    · refine (h4 n hn).trans ?_
      have ht := sc.ν_prob (n + 1) a
      rw [← ht.sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [pow_two]
      exact mul_le_of_le_one_left (ht.nonneg z) (ht.le_one z)
    · rw [h3 n hn]
      exact zero_le_one
  -- the limit of `v_n`
  have h6 : ∀ (m : ℕ) (x : (R.st m).lv.E),
      (inner ℂ (Phi e a (io e m x)) (io e m x) : ℂ).re = ‖Phi e a (io e m x)‖ ^ 2 := fun m x => by
    obtain ⟨W, hW⟩ : ∃ W, W = io e m x := ⟨_, rfl⟩
    have h7 : Tendsto (fun n => (inner ℂ (ph e n a W) W : ℂ).re - ‖ph e n a W‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_zero_of_rec (θ := θ) (c := fun n => 3 * (er R n * ‖W‖ ^ 2)) (m := m)
        (fun n => sub_nonneg.2 (norm_sq_ph_le e n a W)) h2 hθ1
        (fun n => mul_nonneg (by norm_num) (mul_nonneg (er_nonneg n) (sq_nonneg _)))
        ((summable_er.mul_right _).mul_left 3) (fun n hn => ?_) h5
      obtain ⟨x', hx'⟩ := exists_lift e hn x
      have h8 := var_le e n a x' (N := N n) (h1 n) (h2 n) (h3 n) (h4 n)
      have h9 : ‖x'‖ = ‖W‖ := by rw [hW, ← hx', (io e n).norm_map]
      rwa [hx', ← hW, h9] at h8
    have h8 : Tendsto (fun n => (inner ℂ (ph e n a W) W : ℂ).re - ‖ph e n a W‖ ^ 2) atTop
        (𝓝 ((inner ℂ (Phi e a W) W : ℂ).re - ‖Phi e a W‖ ^ 2)) :=
      ((Complex.continuous_re.tendsto _).comp ((tendsto_ph e a W).inner tendsto_const_nhds)).sub
        ((tendsto_ph e a W).norm.pow 2)
    rw [← hW]
    linarith [tendsto_nhds_unique h8 h7]
  have h7 : ∀ w : H, (inner ℂ (Phi e a w) w : ℂ).re = ‖Phi e a w‖ ^ 2 := fun w => by
    have h8 : IsClosed {w : H | (inner ℂ (Phi e a w) w : ℂ).re = ‖Phi e a w‖ ^ 2} :=
      isClosed_eq (Complex.continuous_re.comp ((Phi e a).continuous.inner continuous_id))
        ((Phi e a).continuous.norm.pow 2)
    have h9 : w ∈ closure {w : H | (inner ℂ (Phi e a w) w : ℂ).re = ‖Phi e a w‖ ^ 2} := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨m, -, x, hx⟩ := exists_near e w hε 0
      exact ⟨io e m x, h6 m x, by rwa [dist_comm, dist_eq_norm]⟩
    rwa [h8.closure_eq] at h9
  have h8 : Phi e a * Phi e a - Phi e a = 0 := by
    have h9 : ((Phi e a * Phi e a - Phi e a : H →L[ℂ] H) : H →ₗ[ℂ] H) = 0 := by
      refine (inner_map_self_eq_zero _).1 fun w => ?_
      change (inner ℂ (Phi e a (Phi e a w) - Phi e a w) w : ℂ) = 0
      have h10 : (inner ℂ (Phi e a w) w : ℂ).im = 0 := by
        have h11 := congrArg Complex.im (inner_Phi e a w w)
        rw [← inner_conj_symm w, Complex.conj_im] at h11
        linarith
      rw [inner_sub_left, inner_Phi, inner_self_eq_norm_sq_to_K]
      refine Complex.ext ?_ ?_
      · rw [Complex.sub_re, h7]
        norm_cast
        exact sub_self _
      · rw [Complex.sub_im, h10]
        norm_cast
        exact sub_self _
    refine ContinuousLinearMap.ext fun w => ?_
    exact LinearMap.congr_fun h9 w
  exact sub_eq_zero.1 h8

end Phi

/-- **The operators `Φ(y)`.** -/
theorem phi : stmt_phi.{u} := by
  intro X _ Z o ω sc Sig hJ hSc hSk h0S hS8
  have hmp : ∀ n, Nonempty (Maps (sc.b n)) := fun n => exists_maps (sc.b_prob n) (sc.b_rat n)
  let mp : ∀ n, Maps (sc.b n) := fun n => (hmp n).some
  obtain ⟨ζ, R, e, hT⟩ := exists_limit (sysOf sc mp) hJ hSc hSk h0S hS8
  refine ⟨e.T, Phi e, hT, norm_sq_Phi_le e, continuous_Phi e, Phi_o e, Phi_ω e, fun y hy => ?_,
    fun a ha => ⟨Phi_idem e ha, inner_Phi e a⟩⟩
  obtain ⟨m, k, u, c, h1, h2, h3, h4, h5⟩ := sc.t3 y hy
  exact ⟨k, u, c, h1, h2, h3, h4, Phi_mix e h5⟩

end FinInv.Space
