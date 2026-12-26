import FinInv.ContLatSched

/-!
# The subspaces of the limit

`𝒮` is a sequence of steps (`Sched`, `FinInv/ContLatSched.lean`) for a lattice `L` with a basis `B`, and `e` is the
embedding of its levels `E_n` into `H`. For `f ∈ L` let `HF f` be the closure of the union of the sums of the blocks
with `lab i ≤ f` of all levels.

* `T_mem_HF`: the limit operator maps `HF f` into itself.
* `inner_le`: if `z` is in the sum of the blocks with `low i ≤ f` of `E_m`, `m ≥ n`, and `u ∈ E_n` is orthogonal to the
  blocks with `low i ≤ f` of `E_n`, then `|⟨z, u⟩| ≤ ε_n ‖z‖ ‖u‖`, where `κ_n ε_n ≤ 2^{-n}` and `κ_n` is the sum of the
  norms of the projections onto the blocks of `E_n`. By continuity this holds for `z ∈ HF f` (`inner_HF_le`).
* `Near f v`: `v` is close to the sums of the blocks with `low i ≤ f` of the levels after infinitely many splitting
  steps. All `v ∈ HF f` have this property (`near_of_mem`); the converse is `mem_HF_of_near` in
  `FinInv/ContLatLattice.lean`.
* `split_half`: in a splitting step the last copies of the blocks are close to blocks with smaller labels. So the
  distance of `v` from the closed span of such blocks is at most `2^{-1/2} ‖v‖`, up to small errors.

This is the first part of Section 6 of T. S. Tomar, "Continuous lattices of invariant subspaces", version 2. The
operators `Π_f` of the paper are replaced by the vectors of the property `perp` of the steps.
-/

set_option linter.unusedSectionVars false

namespace FinInv.ContLat

open Polynomial Filter Topology FinInv.Base0 FinInv.Q81 ISP ISP.Base41

universe u

variable {L : Type u} [CompleteLattice L] {Sig : Set ℂ} {en : ℕ → L} {ζ : ℕ → ℂ}

/-! ### General facts on towers -/

section General

variable {𝒯 : Tow Sig L} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emb 𝒯 H)

/-- The sum of the blocks with labels `≤ f`. -/
def lb (𝒯 : Tow Sig L) (f : L) (n : ℕ) : Submodule ℂ (𝒯.lev n).lv.E :=
  bl (𝒯.lev n).lv.lev fun i => (𝒯.lev n).lab i ≤ f

/-- The sum of the blocks with lower bounds `≤ f`. -/
def lo (𝒯 : Tow Sig L) (f : L) (n : ℕ) : Submodule ℂ (𝒯.lev n).lv.E := bl (𝒯.lev n).lv.lev ((𝒯.lev n).low_le f)

theorem bl_mono {I : Type} [Fintype I] [DecidableEq I] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : I → E} {d : ℕ} {h : IsLevel S v d} {P P' : I → Prop}
    (hP : ∀ i, P i → P' i) : bl h P ≤ bl h P' := fun _ hx i hi => hx i fun h' => hi (hP i h')

theorem lb_le_lo (f : L) (n : ℕ) : lb 𝒯 f n ≤ lo 𝒯 f n := bl_mono fun i hi => ((𝒯.lev n).low_lt i).le.trans hi

theorem Emb.ι_JJ (n m : ℕ) (h : n ≤ m) (x : (𝒯.lev n).lv.E) : e.ι m (𝒯.JJ n m h x) = e.ι n x := by
  induction m, h using Nat.le_induction with
  | base => rw [𝒯.JJ_self]
  | succ m h ih => rw [𝒯.JJ_succ n m h, ← ih]; exact e.ι_J m _

theorem JJ_lb {f : L} {n m : ℕ} (h : n ≤ m) {x : (𝒯.lev n).lv.E} (hx : x ∈ lb 𝒯 f n) : 𝒯.JJ n m h x ∈ lb 𝒯 f m := by
  rw [← (𝒯.lev n).lv.lev.sum_pr_apply x, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : (𝒯.lev n).lab i ≤ f
  · exact bl_block (P := fun i => (𝒯.lev m).lab i ≤ f) (i := 𝒯.incl n m h i) (by rwa [𝒯.lab_incl n m h])
      (𝒯.JJ_block n m h ((𝒯.lev n).lv.lev.pr_idem i x))
  · rw [hx i hi, map_zero]
    exact Submodule.zero_mem _

theorem S_bl {n : ℕ} {P : (𝒯.lev n).I → Prop} {x : (𝒯.lev n).lv.E} (hx : x ∈ bl (𝒯.lev n).lv.lev P) :
    (𝒯.lev n).lv.S x ∈ bl (𝒯.lev n).lv.lev P := fun i hi => by
  have h1 := DFunLike.congr_fun ((𝒯.lev n).lv.lev.pr_comm i).eq x
  change (𝒯.lev n).lv.S ((𝒯.lev n).lv.lev.pr i x) = (𝒯.lev n).lv.lev.pr i ((𝒯.lev n).lv.S x) at h1
  rw [← h1, hx i hi, map_zero]

/-- The union of the sums of the blocks with labels `≤ f`. -/
def UF (f : L) : Submodule ℂ H where
  carrier := {y | ∃ n, ∃ x ∈ lb 𝒯 f n, e.ι n x = y}
  zero_mem' := ⟨0, 0, Submodule.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨n, x, hx, rfl⟩ ⟨m, y, hy, rfl⟩
    exact ⟨max n m, 𝒯.JJ n _ (le_max_left n m) x + 𝒯.JJ m _ (le_max_right n m) y,
      Submodule.add_mem _ (JJ_lb _ hx) (JJ_lb _ hy), by rw [map_add, e.ι_JJ, e.ι_JJ]⟩
  smul_mem' := by
    rintro a _ ⟨n, x, hx, rfl⟩
    exact ⟨n, a • x, Submodule.smul_mem _ a hx, map_smul _ _ _⟩

/-- The subspace that belongs to `f ∈ L`. -/
def HF (f : L) : Submodule ℂ H := (UF e f).topologicalClosure

theorem isClosed_HF (f : L) : IsClosed (HF e f : Set H) := Submodule.isClosed_topologicalClosure _

theorem ι_mem_HF {f : L} {n : ℕ} {x : (𝒯.lev n).lv.E} (hx : x ∈ lb 𝒯 f n) : e.ι n x ∈ HF e f :=
  Submodule.le_topologicalClosure _ ⟨n, x, hx, rfl⟩

theorem ι_block_mem {f : L} {n : ℕ} {i : (𝒯.lev n).I} (hi : (𝒯.lev n).lab i ≤ f) {x : (𝒯.lev n).lv.E}
    (hx : (𝒯.lev n).lv.lev.pr i x = x) : e.ι n x ∈ HF e f :=
  ι_mem_HF e (bl_block (P := fun i => (𝒯.lev n).lab i ≤ f) hi hx)

theorem HF_mono {f g : L} (h : f ≤ g) : HF e f ≤ HF e g := by
  refine Submodule.topologicalClosure_mono ?_
  rintro _ ⟨n, x, hx, rfl⟩
  exact ⟨n, x, bl_mono (fun _ hi => hi.trans h) hx, rfl⟩

theorem HF_induction {f : L} {p : H → Prop} (hp : IsClosed {x | p x}) (N : ℕ)
    (h : ∀ m ≥ N, ∀ x ∈ lb 𝒯 f m, p (e.ι m x)) {y : H} (hy : y ∈ HF e f) : p y := by
  have h1 : (UF e f : Set H) ⊆ {x | p x} := by
    rintro _ ⟨n, x, hx, rfl⟩
    have h3 := h _ (le_max_right n N) _ (JJ_lb (le_max_left n N) hx)
    rwa [e.ι_JJ] at h3
  exact closure_minimal h1 hp hy

theorem T_mem_HF {f : L} {y : H} (hy : y ∈ HF e f) : e.T y ∈ HF e f := by
  refine HF_induction e (p := fun y => e.T y ∈ HF e f) ((isClosed_HF e f).preimage e.T.continuous) 0
    (fun m _ x hx => ?_) hy
  have h1 : Tendsto (fun n => e.st n (e.ι m x)) atTop (𝓝 (e.T (e.ι m x))) :=
    (ContinuousLinearMap.apply ℂ H (e.ι m x)).continuous.continuousAt.tendsto.comp e.tendsto_T
  refine (isClosed_HF e f).mem_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [← e.ι_JJ m n hn x, e.st_self]
  exact ι_mem_HF e (S_bl (JJ_lb hn hx))

theorem HF_mem_Lat (f : L) : HF e f ∈ Lat e.T := ⟨isClosed_HF e f, fun _ hy => T_mem_HF e hy⟩

theorem HF_bot : HF e ⊥ = ⊥ := by
  refine le_bot_iff.1 fun y hy => ?_
  refine HF_induction e (p := fun y => y ∈ (⊥ : Submodule ℂ H)) ?_ 0 (fun m _ x hx => ?_) hy
  · have h1 : {y : H | y ∈ (⊥ : Submodule ℂ H)} = {0} := Set.ext fun y => Submodule.mem_bot ℂ
    rw [h1]
    exact isClosed_singleton
  · have h1 : x = 0 := by
      rw [← (𝒯.lev m).lv.lev.sum_pr_apply x]
      exact Finset.sum_eq_zero fun i _ => hx i fun h => (𝒯.lev m).lab_ne i (le_bot_iff.1 h)
    rw [h1, map_zero]
    exact Submodule.zero_mem _

theorem HF_top : HF e ⊤ = ⊤ := by
  refine top_le_iff.1 fun y _ => ?_
  exact e.closed_induction (p := fun y => y ∈ HF e ⊤) (isClosed_HF e ⊤) 0
    (fun m _ x => ι_mem_HF e fun i hi => absurd le_top hi) y

theorem Emb.tendsto_P (v : H) : Tendsto (fun m => e.ι m (e.P m v)) atTop (𝓝 v) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := e.dense v (ε / 2) (by linarith)
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨y, hy⟩ := hn m hm
  have h1 : e.ι m (e.P m v) - v = e.ι m (e.P m (v - e.ι m y)) + (e.ι m y - v) := by
    rw [map_sub, map_sub, e.P_ι]
    abel
  have h2 : ‖e.ι m (e.P m (v - e.ι m y))‖ < ε / 2 := by
    rw [(e.ι m).norm_map]
    refine lt_of_le_of_lt (e.norm_P_le m _) ?_
    rwa [norm_sub_rev]
  rw [dist_eq_norm, h1]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-- A vector of `H` that is almost orthogonal to the orthogonal complement of the sum of the blocks with `low i ≤ f` is
close to this sum. -/
theorem exists_near_lo {f : L} {n : ℕ} {v : H} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u, (𝒯.lev n).Perp f u → ‖inner ℂ v (e.ι n u)‖ ≤ c * ‖u‖) : ∃ a ∈ lo 𝒯 f n, ‖e.P n v - a‖ ≤ c := by
  obtain ⟨a, ha, u, hu, hau⟩ := Submodule.exists_add_mem_mem_orthogonal (K := lo 𝒯 f n) (e.P n v)
  refine ⟨a, ha, ?_⟩
  rw [hau, add_sub_cancel_left]
  have h1 := h u fun x hx => Submodule.inner_right_of_mem_orthogonal hx hu
  have h2 : inner ℂ v (e.ι n u) = inner ℂ u u := by
    rw [← inner_conj_symm, ← e.inner_P, inner_conj_symm, hau, inner_add_left,
      Submodule.inner_right_of_mem_orthogonal ha hu, zero_add]
  rw [h2, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  rcases eq_or_lt_of_le (norm_nonneg u) with h3 | h3
  · rw [← h3]
    exact hc
  · nlinarith

end General

/-! ### The errors -/

section Errors

variable (𝒮 : Sched Sig en ζ)

/-- The numbers `ε_n = 2^{-n} / κ'_n`. -/
noncomputable def Sched.eps (n : ℕ) : ℝ := (1 / 2) ^ n / (𝒮.st n).kp

theorem Sched.kp_pos (n : ℕ) : 0 < (𝒮.st n).kp := lt_of_lt_of_le one_pos (𝒮.st n).one_le

theorem Sched.eps_nonneg (n : ℕ) : 0 ≤ 𝒮.eps n := div_nonneg (by positivity) (𝒮.kp_pos n).le

theorem Sched.eps_le (n : ℕ) : 𝒮.eps n ≤ (1 / 2) ^ n := div_le_self (by positivity) (𝒮.st n).one_le

theorem Sched.kap_eps (n : ℕ) : (𝒮.tow.lev n).kap * 𝒮.eps n ≤ (1 / 2) ^ n := by
  refine (mul_le_mul_of_nonneg_right (𝒮.st n).kap_le (𝒮.eps_nonneg n)).trans (le_of_eq ?_)
  exact mul_div_cancel₀ _ (𝒮.kp_pos n).ne'

theorem Sched.kp_mono {n m : ℕ} (h : n ≤ m) : (𝒮.st n).kp ≤ (𝒮.st m).kp := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (𝒮.kp_le m)

theorem Sched.prod_le {n m : ℕ} (h : n ≤ m) :
    ∏ l ∈ Finset.Ico n m, (1 + 𝒮.β l) ≤ 1 + 𝒮.eps n * (1 - (1 / 2) ^ (m - n)) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    have h0 := 𝒮.eps_nonneg n
    have h1 : 𝒮.eps n ≤ 1 := (𝒮.eps_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))
    set q : ℝ := (1 / 2) ^ (m - n) with hq
    have hq0 : 0 < q := by positivity
    have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : 𝒮.β m ≤ 𝒮.eps n * q / 4 := by
      refine (𝒮.β_le m).trans ?_
      have h3 : ((1 / 2 : ℝ) ^ (m + 2)) / (𝒮.st m).kp ≤ (1 / 2) ^ (m + 2) / (𝒮.st n).kp :=
        div_le_div_of_nonneg_left (by positivity) (𝒮.kp_pos n) (𝒮.kp_mono h)
      refine h3.trans (le_of_eq ?_)
      have h4 : (1 / 2 : ℝ) ^ (m + 2) = (1 / 2) ^ n * q / 4 := by
        rw [hq, ← pow_add, show n + (m - n) = m by omega, pow_add]
        ring
      rw [h4, Sched.eps]
      ring
    have h5 : ((1 / 2 : ℝ)) ^ (m + 1 - n) = q / 2 := by
      rw [show m + 1 - n = (m - n) + 1 by omega, pow_succ, hq]
      ring
    rw [Finset.prod_Ico_succ_top h, h5]
    have h6 := 𝒮.β_nonneg m
    have h7 : 0 ≤ 1 + 𝒮.eps n * (1 - q) := by nlinarith
    refine (mul_le_mul ih (add_le_add_right h2 1) (by linarith) h7).trans ?_
    nlinarith [mul_nonneg h0 hq0.le, mul_nonneg h0 (sub_nonneg.2 hq1), mul_nonneg (mul_nonneg h0 hq0.le)
      (sub_nonneg.2 h1), mul_nonneg (mul_nonneg h0 hq0.le) (mul_nonneg h0 hq0.le)]

theorem Sched.prod_sub_one_le {n m : ℕ} (h : n ≤ m) : ∏ l ∈ Finset.Ico n m, (1 + 𝒮.β l) - 1 ≤ 𝒮.eps n := by
  have h1 := 𝒮.prod_le h
  have h2 : (0 : ℝ) < (1 / 2) ^ (m - n) := by positivity
  nlinarith [𝒮.eps_nonneg n]

end Errors

/-! ### The subspaces -/

section Spaces

variable {𝒮 : Sched Sig en ζ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (e : Emb 𝒮.tow H)

theorem inner_le {f : L} {n m : ℕ} (h : n ≤ m) {z : (𝒮.tow.lev m).lv.E} (hz : z ∈ lo 𝒮.tow f m)
    {u : (𝒮.tow.lev n).lv.E} (hu : (𝒮.tow.lev n).Perp f u) :
    ‖inner ℂ (e.ι m z) (e.ι n u)‖ ≤ 𝒮.eps n * ‖z‖ * ‖u‖ := by
  obtain ⟨u', h1, h2⟩ := 𝒮.tow.descent f n m h hu
  have h3 : inner ℂ (e.ι m z) (e.ι n u) = -inner ℂ z (u' - 𝒮.tow.JJ n m h u) := by
    rw [← e.ι_JJ n m h u, (e.ι m).inner_map_map, inner_sub_right, h1 z hz, zero_sub, neg_neg]
  rw [h3, norm_neg]
  refine (norm_inner_le_norm _ _).trans ?_
  have h4 := h2.trans (mul_le_mul_of_nonneg_right (𝒮.prod_sub_one_le h) (norm_nonneg u))
  have h5 := mul_le_mul_of_nonneg_left h4 (norm_nonneg z)
  linarith

theorem inner_HF_le {f : L} {n : ℕ} {v : H} (hv : v ∈ HF e f) {u : (𝒮.tow.lev n).lv.E}
    (hu : (𝒮.tow.lev n).Perp f u) : ‖inner ℂ v (e.ι n u)‖ ≤ 𝒮.eps n * ‖v‖ * ‖u‖ := by
  refine HF_induction e (p := fun v => ‖inner ℂ v (e.ι n u)‖ ≤ 𝒮.eps n * ‖v‖ * ‖u‖)
    (isClosed_le (continuous_id.inner continuous_const).norm
      ((continuous_const.mul continuous_norm).mul continuous_const)) n (fun m hm x hx => ?_) hv
  have h1 := inner_le e hm (lb_le_lo f m hx) hu
  rwa [← (e.ι m).norm_map x] at h1

/-- The vectors of `HF f` are close to the sums of the blocks with `low i ≤ f`. -/
theorem exists_lo_of_mem {f : L} {v : H} (hv : v ∈ HF e f) (n : ℕ) :
    ∃ a ∈ lo 𝒮.tow f n, ‖e.P n v - a‖ ≤ 𝒮.eps n * ‖v‖ :=
  exists_near_lo e (mul_nonneg (𝒮.eps_nonneg n) (norm_nonneg v)) fun _ hu => inner_HF_le e hv hu

/-- `v` is close to the sums of the blocks with `low i ≤ f` after infinitely many splitting steps. -/
def Near (f : L) (v : H) : Prop :=
  ∀ ε > 0, ∀ N, ∃ s ≥ N, (𝒮.st s).ph = Phase.split ∧ ∃ z ∈ lo 𝒮.tow f (s + 1), ‖e.ι (s + 1) z - v‖ < ε

theorem near_of_forall {f : L} {v : H} {c : ℝ}
    (h : ∀ n, ∃ a ∈ lo 𝒮.tow f n, ‖e.P n v - a‖ ≤ (1 / 2) ^ n * c) : Near e f v := by
  intro ε hε N
  have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * c + ‖e.ι n (e.P n v) - v‖) atTop (𝓝 (0 * c + 0)) := by
    refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const c).add ?_
    have h2 := ((e.tendsto_P v).sub_const v).norm
    rwa [sub_self, norm_zero] at h2
  rw [zero_mul, zero_add] at h1
  obtain ⟨n₀, hn₀⟩ := (h1.eventually_lt_const hε).exists_forall_of_atTop
  obtain ⟨s, h2, h3, -⟩ := 𝒮.exists_cycle (max N n₀)
  obtain ⟨a, ha, h4⟩ := h (s + 1)
  refine ⟨s, (le_max_left _ _).trans h2, h3, a, ha, ?_⟩
  have h5 := hn₀ (s + 1) (by have := (le_max_right N n₀).trans h2; omega)
  have h6 : e.ι (s + 1) a - v = -(e.ι (s + 1) (e.P (s + 1) v - a)) + (e.ι (s + 1) (e.P (s + 1) v) - v) := by
    rw [map_sub]
    abel
  rw [h6]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_neg, (e.ι _).norm_map]
  linarith

theorem near_of_mem {f : L} {v : H} (hv : v ∈ HF e f) : Near e f v :=
  near_of_forall e fun n => by
    obtain ⟨a, ha, h1⟩ := exists_lo_of_mem e hv n
    exact ⟨a, ha, h1.trans (mul_le_mul_of_nonneg_right (𝒮.eps_le n) (norm_nonneg v))⟩

theorem Near.sub {f : L} {v v' : H} (h : Near e f v) (hv' : v' ∈ HF e f) : Near e f (v - v') := by
  -- the levels are those of `v`, so the approximation of `v'` is needed at all late levels
  intro ε hε N
  have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * ‖v'‖ + ‖e.ι n (e.P n v') - v'‖) atTop (𝓝 (0 * ‖v'‖ + 0)) := by
    refine ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).add ?_
    have h2 := ((e.tendsto_P v').sub_const v').norm
    rwa [sub_self, norm_zero] at h2
  rw [zero_mul, zero_add] at h1
  obtain ⟨n₀, hn₀⟩ := (h1.eventually_lt_const (half_pos hε)).exists_forall_of_atTop
  obtain ⟨s, h2, h3, z, hz, h4⟩ := h (ε / 2) (half_pos hε) (max N n₀)
  obtain ⟨a, ha, h5⟩ := exists_lo_of_mem e hv' (s + 1)
  refine ⟨s, (le_max_left _ _).trans h2, h3, z - a, Submodule.sub_mem _ hz ha, ?_⟩
  have h6 := hn₀ (s + 1) (by have := (le_max_right N n₀).trans h2; omega)
  have h7 := h5.trans (mul_le_mul_of_nonneg_right (𝒮.eps_le (s + 1)) (norm_nonneg v'))
  have h8 : e.ι (s + 1) (z - a) - (v - v') = (e.ι (s + 1) z - v) +
      (e.ι (s + 1) (e.P (s + 1) v' - a) - (e.ι (s + 1) (e.P (s + 1) v') - v')) := by
    rw [map_sub, map_sub]
    abel
  rw [h8]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  have h9 := norm_sub_le (e.ι (s + 1) (e.P (s + 1) v' - a)) (e.ι (s + 1) (e.P (s + 1) v') - v')
  rw [(e.ι _).norm_map] at h9
  linarith

/-- **One splitting step.** Let `z` be in the sum of the blocks with `P'` of the level after a splitting step, and let
`N` contain the blocks `φ i` with `P' (inc i)`. Then the distance of every `v` from `N` is at most `2^{-1/2} ‖v‖`, up to
errors that are small if `z` and `v` are close to each other. -/
theorem split_half {s : ℕ} (hs : (𝒮.st s).ph = Phase.split) {N : Submodule ℂ H} {P' : (𝒮.tow.lev (s + 1)).I → Prop}
    (hN : ∀ i j, P' ((𝒮.tow.K s).inc i) → WayBelow ((𝒮.tow.lev (s + 1)).lab j) ((𝒮.tow.lev s).lab i) →
      (𝒮.tow.lev (s + 1)).lab j ≤ (𝒮.tow.lev (s + 1)).low ((𝒮.tow.K s).inc i) →
        ∀ x, (𝒮.tow.lev (s + 1)).lv.lev.pr j x = x → e.ι (s + 1) x ∈ N)
    {z : (𝒮.tow.lev (s + 1)).lv.E} (hz : z ∈ bl (𝒮.tow.lev (s + 1)).lv.lev P') (v : H) :
    ∃ h ∈ N, ‖v - h‖ ≤ (√2)⁻¹ * ‖v‖ + ‖v - e.ι s (e.P s v)‖ + ‖e.ι (s + 1) z - e.ι s (e.P s v)‖ +
      (1 / 2) ^ s * (‖v‖ + ‖e.ι (s + 1) z - e.ι s (e.P s v)‖) := by
  have ht := 𝒮.trans s
  unfold Trans at ht
  rw [hs] at ht
  obtain ⟨⟨⟨φ, hφ⟩, hfirst, -, -⟩, -⟩ := ht
  set 𝔏 := 𝒮.tow.lev s with h𝔏
  set K := 𝒮.tow.K s with hK
  set u := e.P s v with hu
  set ω := ‖e.ι (s + 1) z - e.ι s u‖ with hω
  have hω' : ‖z - K.J u‖ = ω := by
    rw [hω, ← e.ι_J s u, ← map_sub, (e.ι _).norm_map]
    rfl
  set z₀ : 𝔏.lv.E := iadj K.V z 0 with hz₀
  have hz₀m : z₀ ∈ bl 𝔏.lv.lev fun i => P' (K.inc i) := hfirst P' z hz
  have hun : ‖u‖ ≤ ‖v‖ := e.norm_P_le s v
  have hr2 : (0 : ℝ) < (√2)⁻¹ := by positivity
  have hr2' : (√2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  have hrn : ‖((√2 : ℝ) : ℂ)⁻¹‖ = (√2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  -- the first component of `z` is close to that of `J u`
  have h1 : ‖z₀ - ((√2 : ℝ) : ℂ)⁻¹ • u‖ ≤ ω := by
    have h2 : z₀ - ((√2 : ℝ) : ℂ)⁻¹ • u = iadj K.V (z - K.J u) 0 := by
      have h3 : iadj K.V (K.J u) = jc K.n u := iadj_apply _ _
      rw [map_sub, h3]
      change _ = iadj K.V z 0 - jc K.n u 0
      rw [jc_zero]
    rw [h2, ← hω']
    refine le_trans ?_ (norm_iadj_le K.V _)
    have h3 := Cop.norm_sq (iadj K.V (z - K.J u))
    have h4 : ‖iadj K.V (z - K.J u) 0‖ ^ 2 ≤ ‖iadj K.V (z - K.J u)‖ ^ 2 := by
      rw [h3]
      exact Finset.single_le_sum (f := fun j => ‖iadj K.V (z - K.J u) j‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ 0)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4
  have hz₀n : ‖z₀‖ ≤ ‖v‖ + ω := by
    have h2 : ‖z₀‖ ≤ ‖z₀ - ((√2 : ℝ) : ℂ)⁻¹ • u‖ + ‖((√2 : ℝ) : ℂ)⁻¹ • u‖ := by
      simpa using norm_add_le (z₀ - ((√2 : ℝ) : ℂ)⁻¹ • u) (((√2 : ℝ) : ℂ)⁻¹ • u)
    rw [norm_smul, hrn] at h2
    nlinarith [norm_nonneg u]
  -- the vectors of the blocks `φ i`
  choose y hy1 hy2 using fun i => (hφ i).2.2.2 (𝔏.lv.lev.pr i z₀) (𝔏.lv.lev.pr_idem i z₀)
  classical
  let y' : 𝔏.I → (𝒮.tow.lev (s + 1)).lv.E := fun i => if P' (K.inc i) then y i else 0
  have hy' : ∀ i, ‖K.V (emb (Fin.last (K.n + 1)) (𝔏.lv.lev.pr i z₀)) - y' i‖ ≤ 𝒮.eps s * (‖𝔏.lv.lev.pr i‖ * ‖z₀‖) :=
    fun i => by
      by_cases hi : P' (K.inc i)
      · have h2 : y' i = y i := ite_eq_left hi
        rw [h2]
        exact (hy2 i).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (𝒮.eps_nonneg s))
      · have h2 : y' i = 0 := ite_eq_right hi
        have h3 : (emb (Fin.last (K.n + 1)) (0 : 𝔏.lv.E) : Cop 𝔏.lv.E (K.n + 1)) = 0 := by
          rw [← norm_eq_zero, norm_emb, norm_zero]
        rw [h2, hz₀m i hi, h3, map_zero, sub_zero, norm_zero]
        exact mul_nonneg (𝒮.eps_nonneg s) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨e.ι (s + 1) (∑ i, y' i), ?_, ?_⟩
  · rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : P' (K.inc i)
    · have h2 : y' i = y i := ite_eq_left hi
      rw [h2]
      exact hN i (φ i) hi (hφ i).1 (hφ i).2.2.1 _ (hy1 i)
    · have h2 : y' i = 0 := ite_eq_right hi
      rw [h2, map_zero]
      exact Submodule.zero_mem _
  · -- the decomposition of `v`
    have hadd : ∀ (j : Fin (K.n + 1 + 1)) (a b : 𝔏.lv.E),
        (emb j (a + b) : Cop 𝔏.lv.E (K.n + 1)) = emb j a + emb j b := by
      intro j a b
      refine Cop.ext fun k => ?_
      change (emb j (a + b) : Cop 𝔏.lv.E (K.n + 1)) k = (emb j a : Cop 𝔏.lv.E (K.n + 1)) k +
        (emb j b : Cop 𝔏.lv.E (K.n + 1)) k
      by_cases hk : k = j
      · rw [hk, emb_self, emb_self, emb_self]
      · rw [emb_ne hk, emb_ne hk, emb_ne hk, add_zero]
    have hsum : (emb (Fin.last (K.n + 1)) z₀ : Cop 𝔏.lv.E (K.n + 1)) =
        ∑ i, emb (Fin.last (K.n + 1)) (𝔏.lv.lev.pr i z₀) := by
      let ψ : 𝔏.lv.E →+ Cop 𝔏.lv.E (K.n + 1) := AddMonoidHom.mk' (emb (Fin.last (K.n + 1))) (hadd _)
      have h2 : ψ z₀ = ∑ i, ψ (𝔏.lv.lev.pr i z₀) := by rw [← map_sum, 𝔏.lv.lev.sum_pr_apply]
      exact h2
    have hJ : K.J u = K.V (emb 0 (((√2 : ℝ) : ℂ)⁻¹ • u)) +
        (K.V (emb (Fin.last (K.n + 1)) (((√2 : ℝ) : ℂ)⁻¹ • u - z₀)) + K.V (emb (Fin.last (K.n + 1)) z₀)) := by
      rw [← map_add, ← hadd, sub_add_cancel, ← map_add]
      change K.V (jc K.n u) = _
      congr 1
      refine Cop.ext fun k => ?_
      change jc K.n u k = (emb 0 (((√2 : ℝ) : ℂ)⁻¹ • u) : Cop 𝔏.lv.E (K.n + 1)) k +
        (emb (Fin.last (K.n + 1)) (((√2 : ℝ) : ℂ)⁻¹ • u) : Cop 𝔏.lv.E (K.n + 1)) k
      by_cases h0 : k = 0
      · rw [h0, jc_zero, emb_self, emb_ne (last_ne_zero K.n).symm, add_zero]
      · by_cases h9 : k = Fin.last (K.n + 1)
        · rw [h9, jc_last, emb_self, emb_ne (last_ne_zero K.n), zero_add]
        · rw [jc_mid u h0 h9, emb_ne h0, emb_ne h9, add_zero]
    have hsplit : v - e.ι (s + 1) (∑ i, y' i) = (v - e.ι s u) + e.ι (s + 1) (K.V (emb 0 (((√2 : ℝ) : ℂ)⁻¹ • u)) +
        (K.V (emb (Fin.last (K.n + 1)) (((√2 : ℝ) : ℂ)⁻¹ • u - z₀)) +
          ∑ i, (K.V (emb (Fin.last (K.n + 1)) (𝔏.lv.lev.pr i z₀)) - y' i))) := by
      rw [Finset.sum_sub_distrib, ← map_sum K.V, ← hsum]
      have h2 : e.ι s u = e.ι (s + 1) (K.J u) := (e.ι_J s u).symm
      rw [h2, hJ]
      simp only [map_add, map_sub]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [(e.ι _).norm_map]
    have h2 : ‖K.V (emb 0 (((√2 : ℝ) : ℂ)⁻¹ • u))‖ ≤ (√2)⁻¹ * ‖v‖ := by
      rw [K.V.norm_map, norm_emb, norm_smul, hrn]
      exact mul_le_mul_of_nonneg_left hun hr2.le
    have h3 : ‖K.V (emb (Fin.last (K.n + 1)) (((√2 : ℝ) : ℂ)⁻¹ • u - z₀))‖ ≤ ω := by
      rw [K.V.norm_map, norm_emb, norm_sub_rev]
      exact h1
    have h4 : ‖∑ i, (K.V (emb (Fin.last (K.n + 1)) (𝔏.lv.lev.pr i z₀)) - y' i)‖ ≤ (1 / 2) ^ s * (‖v‖ + ω) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hy' i).trans ?_)
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      calc 𝒮.eps s * ((∑ i, ‖𝔏.lv.lev.pr i‖) * ‖z₀‖) = 𝔏.kap * 𝒮.eps s * ‖z₀‖ := by rw [CLevel.kap]; ring
        _ ≤ (1 / 2) ^ s * (‖v‖ + ω) := mul_le_mul (𝒮.kap_eps s) hz₀n (norm_nonneg _) (by positivity)
    have h5 := norm_add_le (K.V (emb 0 (((√2 : ℝ) : ℂ)⁻¹ • u)))
      (K.V (emb (Fin.last (K.n + 1)) (((√2 : ℝ) : ℂ)⁻¹ • u - z₀)) +
        ∑ i, (K.V (emb (Fin.last (K.n + 1)) (𝔏.lv.lev.pr i z₀)) - y' i))
    have h6 := norm_add_le (K.V (emb (Fin.last (K.n + 1)) (((√2 : ℝ) : ℂ)⁻¹ • u - z₀)))
      (∑ i, (K.V (emb (Fin.last (K.n + 1)) (𝔏.lv.lev.pr i z₀)) - y' i))
    linarith

end Spaces

end FinInv.ContLat
