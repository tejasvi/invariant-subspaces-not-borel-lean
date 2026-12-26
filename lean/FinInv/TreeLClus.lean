import FinInv.TreeLOrd

/-!
# Every cluster gives an element of `L` or a branch

The notation is that of `FinInv/TreeLOrd.lean`. This belongs to T. S. Tomar, "Operators with invariant subspaces do
not form a Borel set", Lemma 5.4 (waiting nodes) and Proposition 6.3. The proofs follow `FinInv/TreeWait.lean`.

* `node_seq`: let `ρ n` be good nodes with `bt (ρ n) ≤ n` and `rn n (ρ m) = ρ n` for `n ≤ m`. Then `ρ` is constant for
  all large `n`, or there is an infinite branch `x` with `ρ n = rho x n` for all `n`.
* `Cmp L S Q m t`: the compression of the operator `Q` to `E_m` is the mean of the projections of the two labels of `t`,
  up to `4 λ_m`. `cmp_lab`: this holds for the projection of a label of a later level that belongs to `t` at the time
  `m`.
* `both_zero`: **waiting nodes.** Let `Q_k v → v` along a filter for operators `Q_k` of norm `≤ 1`, and suppose that for
  every large `m > bt t` the property `Cmp L S (Q_k) m t` holds eventually. Then `v = 0`. On every level `E_m` the
  projection of `v` is close to its projections for both labels of `t` (`near_both`), and in every copy of an earlier
  level these two labels have the infimum `0`. So `split_zero` (`FinInv/GenLMeet.lean`) can be applied.
* `exists_prj`: if `w` is orthogonal to `q(T)v` for all polynomials `q`, then there is `z ∈ L ⊔ [S]` with `v ∈ Hz z`
  and `w ⊥ Hz z`. By `exists_cluster` there is a sequence of labels for `v` and `w`. Along an ultrafilter it is
  constant with a value in `L`, or its labels belong to nodes that are not good, or their nodes at the time `m` are
  `ρ m` as in `node_seq`. If `ρ` is constant for large `m`, or if the nodes are not good, then `v = 0`. If `ρ` belongs
  to a branch, this branch is the element `z`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.TreeL

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Gen FinInv.FinHt Classical Polynomial Filter Topology
open FinInv.Tree (Good par norm_sq_sub_sp)

/-! ### Sequences of nodes -/

/-- **Compatible sequences of nodes.** -/
theorem node_seq {S : ℕ → Bool} {ρ : ℕ → ℕ} (h1 : ∀ n, bt (ρ n) ≤ n) (h2 : ∀ n m, n ≤ m → rn n (ρ m) = ρ n)
    (h3 : ∀ n, Good S (ρ n)) : (∃ t n₀, ∀ n ≥ n₀, ρ n = t) ∨ ∃ x ∈ Brs S, ∀ n, ρ n = rho x n := by
  by_cases hcon : ∃ t n₀, ∀ n ≥ n₀, ρ n = t
  · exact Or.inl hcon
  push Not at hcon
  right
  -- the next node
  have h5 : ∀ T : {T // ∃ n, ρ n = T}, ∃ T' : {T // ∃ n, ρ n = T}, T'.1 ≠ 0 ∧ par T'.1 = T.1 := by
    rintro ⟨T, m, hm⟩
    have h6 : ∃ d, ρ (m + d) ≠ T := by
      obtain ⟨n, hn, h7⟩ := hcon T m
      exact ⟨n - m, by rwa [Nat.add_sub_of_le hn]⟩
    obtain ⟨d, hd, hmin⟩ : ∃ d, ρ (m + d) ≠ T ∧ ∀ k < d, ¬ ρ (m + k) ≠ T :=
      ⟨Nat.find h6, Nat.find_spec h6, fun k => Nat.find_min h6⟩
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := by
      cases d with
      | zero => exact absurd hm hd
      | succ k => exact ⟨k, rfl⟩
    have h7 : ρ (m + k) = T := not_not.1 (hmin k (Nat.lt_succ_self k))
    have h8 := h2 (m + k) (m + (k + 1)) (by omega)
    rw [h7] at h8
    have h9 : m + k < bt (ρ (m + (k + 1))) := by
      by_contra h10
      rw [rn_of_le (not_lt.1 h10)] at h8
      exact hd h8
    have h10 : ρ (m + (k + 1)) ≠ 0 := ne_zero_of_lt h9
    have h11 := bt_par_lt h10
    have h12 := h1 (m + (k + 1))
    rw [rn_of_lt h9, rn_of_le (show bt (par (ρ (m + (k + 1)))) ≤ m + k by omega)] at h8
    exact ⟨⟨ρ (m + (k + 1)), m + (k + 1), rfl⟩, h10, h8⟩
  choose nx hnx0 hnx using h5
  have h0 : ρ 0 = 0 := by
    by_contra h
    exact absurd (h1 0) (not_le.2 (bt_pos h))
  let z : ℕ → {T // ∃ n, ρ n = T} := fun k => Nat.rec ⟨ρ 0, 0, rfl⟩ (fun _ T => nx T) k
  have hz : ∀ k, z (k + 1) = nx (z k) := fun _ => rfl
  let x : ℕ → ℕ := fun k => idx (z (k + 1)).1
  have hx : ∀ k, nod x k = (z k).1 := fun k => by
    induction k with
    | zero => exact h0.symm
    | succ k ih =>
      change Nat.pair (nod x k) (idx (z (k + 1)).1) + 1 = (z (k + 1)).1
      have h6 : par (z (k + 1)).1 = (z k).1 := by rw [hz]; exact hnx (z k)
      have h7 : (z (k + 1)).1 ≠ 0 := by rw [hz]; exact hnx0 (z k)
      rw [ih, ← h6]
      exact pair_par h7
  refine ⟨x, fun k => ?_, fun n => ?_⟩
  · obtain ⟨j, hj⟩ := (z k).2
    have h6 := h3 j 0
    rw [hj, ← hx k] at h6
    exact h6
  · obtain ⟨j, hj⟩ := (z n).2
    have h6 : n ≤ j := by
      have h7 := le_bt_nod x n
      rw [hx n, ← hj] at h7
      exact h7.trans (h1 j)
    unfold rho
    rw [hx n, ← hj, h2 n j h6]

/-- A sequence of nodes along an ultrafilter. -/
theorem node_const {ι : Type} (U : Ultrafilter ι) (t : ι → ℕ) (m : ℕ) :
    ∃ r, bt r ≤ m ∧ ∀ᶠ k in (U : Filter ι), rn m (t k) = r := by
  let f : ι → Nd m := fun k => ⟨rn m (t k), bt_rn_le m (t k)⟩
  obtain ⟨r, hr⟩ := (U.map f).eq_pure_of_finite
  refine ⟨r.1, r.2, ?_⟩
  have h1 : {r} ∈ U.map f := by
    rw [hr]
    exact Set.mem_singleton r
  filter_upwards [Ultrafilter.mem_map.1 h1] with k hk
  exact congrArg Subtype.val (Set.mem_singleton_iff.1 hk)

/-- **The nodes of good nodes** along an ultrafilter. -/
theorem node_lim {ι : Type} {S : ℕ → Bool} (U : Ultrafilter ι) {t : ι → ℕ}
    (h : ∀ᶠ k in (U : Filter ι), Good S (t k)) :
    (∃ r n₀, Good S r ∧ ∀ m ≥ n₀, ∀ᶠ k in (U : Filter ι), rn m (t k) = r) ∨
      ∃ x ∈ Brs S, ∀ m, ∀ᶠ k in (U : Filter ι), rn m (t k) = rho x m := by
  choose ρ r1 hρ using node_const U t
  have r2 : ∀ m m', m ≤ m' → rn m (ρ m') = ρ m := fun m m' h => by
    obtain ⟨k, hk, hk'⟩ := ((hρ m).and (hρ m')).exists
    rw [← hk', rn_rn h, hk]
  have r3 : ∀ m, Good S (ρ m) := fun m => by
    obtain ⟨k, hk, hk'⟩ := ((hρ m).and h).exists
    exact hk ▸ good_rn m hk'
  rcases node_seq r1 r2 r3 with ⟨r, n₀, hr⟩ | ⟨x, hx, hxρ⟩
  · refine Or.inl ⟨r, n₀, hr n₀ le_rfl ▸ r3 n₀, fun m hm => ?_⟩
    rw [← hr m hm]
    exact hρ m
  · refine Or.inr ⟨x, hx, fun m => ?_⟩
    rw [← hxρ m]
    exact hρ m

/-! ### Waiting nodes -/

variable {L : Type} [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L] {S : ℕ → Bool}

/-- The compression to `E_m` is the mean of the projections of the two labels of `t`, up to an error. -/
def Cmp (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L] (S : ℕ → Bool) (Q : ell2 →L[ℂ] ell2)
    (m t : ℕ) (ht : bt t ≤ m) : Prop :=
  ∀ x y : ((gl L S).lv m).E, ‖(inner ℂ (io (el L S) m y) (Q (io (el L S) m x)) : ℂ) -
    1 / 2 * (inner ℂ y (sp (gl L S) m (sgn m) (lab L S m t ht false) x) +
      inner ℂ y (sp (gl L S) m (sgn m) (lab L S m t ht true) x))‖ ≤ 4 * (gl L S).lam m * ‖x‖ * ‖y‖

theorem cmp_lab {m N t s : ℕ} (hN : m < N) (hs : bt s ≤ N) (b : Bool) (hg : Good S s) (h : rn m s = t) (ht : bt t < m) :
    Cmp L S (pp (el L S) N (lab L S N s hs b)) m t ht.le := by
  subst h
  exact fun x y => comp_two hN hs b x y hg ht

/-- The quadratic form. -/
theorem Cmp.re {Q : ell2 →L[ℂ] ell2} {m t : ℕ} {ht : bt t ≤ m} (h : Cmp L S Q m t ht) (y : ((gl L S).lv m).E) :
    |(inner ℂ (io (el L S) m y) (Q (io (el L S) m y)) : ℂ).re -
      1 / 2 * (‖sp (gl L S) m (sgn m) (lab L S m t ht false) y‖ ^ 2 +
        ‖sp (gl L S) m (sgn m) (lab L S m t ht true) y‖ ^ 2)| ≤ 4 * (gl L S).lam m * ‖y‖ ^ 2 := by
  have h1 := (Complex.abs_re_le_norm _).trans (h y y)
  have h11 : ∀ b, (inner ℂ y (sp (gl L S) m (sgn m) (lab L S m t ht b) y) : ℂ).re =
      ‖sp (gl L S) m (sgn m) (lab L S m t ht b) y‖ ^ 2 := fun b => by
    rw [norm_sq_sp, inner_sp]
  rw [Complex.sub_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.add_re,
    h11, h11, mul_assoc, ← sq] at h1
  exact h1

section Filter

variable {ι : Type} {U : Filter ι} [NeBot U] {Q : ι → ell2 →L[ℂ] ell2} (hQ : ∀ k x, ‖Q k x‖ ≤ ‖x‖) {v : ell2}
  (hv : Tendsto (fun k => Q k v) U (𝓝 v))
include hQ hv

/-- **A bound for the compressions** gives a bound for the vector. -/
theorem sq_le_of_lim {v' : ell2} (hv' : ‖v'‖ ≤ ‖v‖) {B : ℝ} (hB : ∀ᶠ k in U, (inner ℂ v' (Q k v') : ℂ).re ≤ B) :
    ‖v‖ ^ 2 ≤ B + 2 * ‖v - v'‖ * ‖v‖ := by
  have h1 : Tendsto (fun k => (inner ℂ v (Q k v) : ℂ).re) U (𝓝 (‖v‖ ^ 2)) := by
    have h2 := (Complex.continuous_re.tendsto _).comp ((tendsto_const_nhds (x := v)).inner hv)
    have h3 : (inner ℂ v v : ℂ).re = ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    rwa [h3] at h2
  refine le_of_tendsto h1 ?_
  filter_upwards [hB] with k hk
  have h2 : (inner ℂ v (Q k v) : ℂ) = inner ℂ v' (Q k v') + (inner ℂ (v - v') (Q k v) + inner ℂ v' (Q k (v - v'))) := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    ring
  have h3 := (norm_inner_le_norm (𝕜 := ℂ) (v - v') (Q k v)).trans
    (mul_le_mul_of_nonneg_left (hQ k v) (norm_nonneg _))
  have h4 := (norm_inner_le_norm (𝕜 := ℂ) v' (Q k (v - v'))).trans
    (mul_le_mul hv' (hQ k _) (norm_nonneg _) (norm_nonneg _))
  have h5 := (Complex.re_le_norm (inner ℂ (v - v') (Q k v) + inner ℂ v' (Q k (v - v')))).trans (norm_add_le _ _)
  rw [h2, Complex.add_re]
  linarith

/-- **Both labels** of the node are close. -/
theorem near_both {m t : ℕ} {ht : bt t ≤ m} (h : ∀ᶠ k in U, Cmp L S (Q k) m t ht) (b : Bool) :
    ‖TT (gl L S) m false (lab L S m t ht b) (pj (el L S) m v)‖ ≤
      √(2 * (4 * (gl L S).lam m * ‖v‖ ^ 2 + 2 * rs (el L S) m v * ‖v‖)) := by
  obtain ⟨y, hy⟩ : ∃ y, y = pj (el L S) m v := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Bool → ℝ, A = fun b => ‖sp (gl L S) m (sgn m) (lab L S m t ht b) y‖ ^ 2 := ⟨_, rfl⟩
  have hl := (gl L S).lam_pos m
  have h7 : ‖y‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hy ▸ norm_pj_le (el L S) m v) 2
  have hyv : ‖io (el L S) m y‖ ≤ ‖v‖ := by
    rw [(io (el L S) m).norm_map, hy]
    exact norm_pj_le (el L S) m v
  have h6 : ‖v‖ ^ 2 ≤ (1 / 2 * (A false + A true) + 4 * (gl L S).lam m * ‖v‖ ^ 2) +
      2 * ‖v - io (el L S) m y‖ * ‖v‖ := by
    refine sq_le_of_lim hQ hv hyv ?_
    filter_upwards [h] with k hk
    have h9 := (abs_le.1 (hk.re y)).2
    have h10 := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 4 * (gl L S).lam m by positivity)
    rw [hA]
    dsimp only
    linarith
  have h8 : ∀ b, A b ≤ ‖y‖ ^ 2 := fun b => by
    rw [hA]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sp_le _ _ _ _) 2
  refine Real.le_sqrt_of_sq_le ?_
  rw [← hy, TT_false, norm_sq_sub_sp]
  have e0 := h8 false
  have e1 := h8 true
  have e2 : ‖sp (gl L S) m (sgn m) (lab L S m t ht b) y‖ ^ 2 = A b := by rw [hA]
  have e3 : rs (el L S) m v = ‖v - io (el L S) m y‖ := by rw [hy]; rfl
  rw [e2, e3]
  cases b <;> linarith

/-- **Waiting nodes.** -/
theorem both_zero {t n₀ : ℕ} (hg : Good S t) (h : ∀ m ≥ n₀, ∀ ht : bt t < m, ∀ᶠ k in U, Cmp L S (Q k) m t ht.le) :
    v = 0 := by
  have hlim : Tendsto (fun m => √(2 * (4 * (gl L S).lam m * ‖v‖ ^ 2 + 2 * rs (el L S) m v * ‖v‖))) atTop (𝓝 0) := by
    have h1 := (((gl L S).tendsto_lam.const_mul 4).mul_const (‖v‖ ^ 2)).add
      (((tendsto_rs (el L S) v).const_mul 2).mul_const ‖v‖)
    have h2 := (Real.continuous_sqrt.tendsto _).comp (h1.const_mul 2)
    rwa [mul_zero, zero_mul, mul_zero, zero_mul, add_zero, mul_zero, Real.sqrt_zero] at h2
  refine split_zero (el L S) false (T := bt t + 1) fun n hn hs ε hε => ?_
  have hev : Even n := not_not.1 (of_decide_eq_false hs)
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const hε).exists_forall_of_atTop
  have ht : bt t < n + (N + n₀) := by omega
  have h3 := near_both hQ hv (h (n + (N + n₀)) (by omega) ht)
  refine ⟨N + n₀, lab L S _ t ht.le false, lab L S _ t ht.le true, fun c => spl_inf hev ?_,
    (h3 false).trans (hN _ (by omega)).le, (h3 true).trans (hN _ (by omega)).le⟩
  obtain ⟨β, hβ⟩ := cm_wait L S n (show bt t < n by omega) hg (N + n₀) c
  rw [hβ, hβ]
  refine Un.br_inf (L := L) (V := Vt n) (fun he => ?_) (Un.br_ne_top (L := L) (V := Vt n) _)
  have h4 : xor true β = xor false β := congrArg Prod.snd (Un.br_inj (L := L) (V := Vt n) he)
  cases β <;> simp at h4

end Filter

/-! ### Clusters -/

/-- Limits of projections of labels that have one image at infinitely many times. -/
theorem lim_eq {ι : Type} {U : Filter ι} [NeBot U] {n : ι → ℕ} {a : ∀ k, (gl L S).P (n k)} {v u : ell2}
    (hv : Tendsto (fun k => pp (el L S) (n k) (a k) v) U (𝓝 u)) (θ : ST (gl L S))
    (h : ∀ N, ∃ m ≥ N, ∃ q, θ.I m = {q} ∧
      ∀ᶠ k in U, ‖pp (el L S) (n k) (a k) v - pp (el L S) m q v‖ ≤ er (el L S) m v) :
    Ps (el L S) θ v = u := by
  have h1 : ∀ ε : ℝ, 0 < ε → ‖Ps (el L S) θ v - u‖ ≤ 2 * ε := fun ε hε => by
    obtain ⟨N, hN⟩ := ((tendsto_er (el L S) v).eventually_lt_const hε).exists_forall_of_atTop
    obtain ⟨m, hm, q, hq, hk⟩ := h N
    have h2 := le_of_tendsto (hv.sub_const _).norm hk
    have h3 := rate_Ps (el L S) θ hq v
    have h4 := norm_sub_le (Ps (el L S) θ v - pp (el L S) m q v) (u - pp (el L S) m q v)
    rw [sub_sub_sub_cancel_right] at h4
    linarith [hN m hm]
  refine sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)))
  linarith [h1 (ε / 2) (half_pos hε)]

/-- A label with one image under all copies. -/
theorem rate_lab {m N s : ℕ} (hN : m < N) (hs : bt s ≤ N) (b : Bool) {q : (gl L S).P m}
    (h : ∀ d, ∀ hs' : bt s ≤ m + d + 1, ∀ c, GT.cm (gl L S) m (d + 1) c (lab L S (m + d + 1) s hs' b) = q) (v : ell2) :
    ‖pp (el L S) N (lab L S N s hs b) v - pp (el L S) m q v‖ ≤ er (el L S) m v := by
  obtain ⟨d, rfl⟩ : ∃ d, N = m + d + 1 := ⟨N - m - 1, by omega⟩
  exact rate_of (el L S) (d := d + 1) (h d hs) v

/-- **The element** for a pair of vectors. -/
theorem exists_prj {v w : ell2} (hvw : ∀ q : ℂ[X], inner ℂ w (aeval (fL L S) q v) = 0) :
    ∃ z : Un L ↥(Brs S), Pz z v = v ∧ Pz z w = 0 := by
  obtain ⟨n, a, hn, hv, hw⟩ := exists_cluster (el L S) (v := v) (w := w) hvw
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, U = hyperfilter ℕ := ⟨_, rfl⟩
  have hUt : (U : Filter ℕ) ≤ atTop := hU ▸ Nat.hyperfilter_le_atTop
  replace hv := hv.mono_left hUt
  replace hw := hw.mono_left hUt
  have hnt : ∀ m, ∀ᶠ k in (U : Filter ℕ), m < n k := fun m =>
    hUt ((eventually_gt_atTop m).mono fun k hk => hk.trans_le (hn k))
  -- it suffices to show `v = 0`, or to find an element
  have hzero : v = 0 → ∃ z : Un L ↥(Brs S), Pz z v = v ∧ Pz z w = 0 := fun h =>
    ⟨⊥, by rw [h, map_zero], Pz_bot w⟩
  have hall : ∀ᶠ k in (U : Filter ℕ), (∃ x, a k = ell L S (n k) x) ∨ ∃ t h b, a k = lab L S (n k) t h b :=
    Eventually.of_forall fun k => exists_lab L S (a k)
  rcases Ultrafilter.eventually_or.1 hall with h | h
  · -- an element of `L`
    let f : ℕ → L := fun k => if h : ∃ x, a k = ell L S (n k) x then h.choose else ⊥
    have hf : ∀ᶠ k in (U : Filter ℕ), a k = ell L S (n k) (f k) := by
      filter_upwards [h] with k hk
      change a k = ell L S (n k) (if h : ∃ x, a k = ell L S (n k) x then h.choose else ⊥)
      rw [dite_eq_left hk]
      exact hk.choose_spec
    obtain ⟨x, hx⟩ := (U.map f).eq_pure_of_finite
    have h1 : {x} ∈ U.map f := by
      rw [hx]
      exact Set.mem_singleton x
    have h2 : ∀ᶠ k in (U : Filter ℕ), a k = ell L S (n k) x := by
      filter_upwards [hf, Ultrafilter.mem_map.1 h1] with k hk hk'
      rw [hk, Set.mem_singleton_iff.1 hk']
    have h3 : ∀ u u' : ell2, Tendsto (fun k => pp (el L S) (n k) (a k) u) (U : Filter ℕ) (𝓝 u') →
        Pz (Un.el x : Un L ↥(Brs S)) u = u' := fun u u' h4 => by
      have h5 := ((tendsto_Ps_of (el L S) (els L S x) (s := fun n => ell L S n x) (fun _ => rfl) u).comp
        (tendsto_atTop_mono hn tendsto_id)).mono_left hUt
      refine tendsto_nhds_unique h5 (h4.congr' ?_)
      filter_upwards [h2] with k hk
      exact congrArg (fun c => pp (el L S) (n k) c u) hk
    exact ⟨Un.el x, h3 v v hv, h3 w 0 hw⟩
  -- labels
  let t : ℕ → ℕ := fun k => if h : ∃ t h b, a k = lab L S (n k) t h b then h.choose else 0
  have ht : ∀ᶠ k in (U : Filter ℕ), ∃ h b, a k = lab L S (n k) (t k) h b := by
    filter_upwards [h] with k hk
    have h1 : t k = hk.choose := dite_eq_left hk
    rw [h1]
    exact hk.choose_spec
  have hg : ∀ᶠ k in (U : Filter ℕ), Good S (t k) ∨ ¬ Good S (t k) := Eventually.of_forall fun k => Classical.em _
  rcases Ultrafilter.eventually_or.1 hg with hg | hg
  · rcases node_lim U hg with ⟨r, n₀, hr, h1⟩ | ⟨x, hx, h1⟩
    · -- a waiting node
      refine hzero (both_zero (L := L) (fun k x => norm_pp_le (el L S) (n k) (a k) x) hv (n₀ := n₀) hr
        fun m hm hr' => ?_)
      filter_upwards [ht, hg, h1 m hm, hnt m] with k ⟨h2, b, h3⟩ h4 h5 h6
      rw [h3]
      exact cmp_lab h6 h2 b h4 h5 hr'
    · -- a branch
      have h2 : ∀ u u' : ell2, Tendsto (fun k => pp (el L S) (n k) (a k) u) (U : Filter ℕ) (𝓝 u') →
          Pz (Un.br ⟨x, hx⟩ : Un L ↥(Brs S)) u = u' := fun u u' h4 => by
        refine lim_eq h4 (brs L ⟨x, hx⟩) fun N => ⟨bt (nod x N), le_bt_nod x N, _, brI_birth L S x N, ?_⟩
        filter_upwards [ht, hg, h1 (bt (nod x N)), hnt (bt (nod x N))] with k ⟨h5, b, h6⟩ h7 h8 h9
        rw [rho_birth] at h8
        rw [h6]
        refine rate_lab h9 h5 b (fun d hs' c => ?_) u
        exact (cm_born L S _ d c hs' b h7 (by rw [h8])).trans (lab_congr L S _ _ h8 rfl)
      exact ⟨_, h2 v v hv, h2 w 0 hw⟩
  · -- nodes that are not good
    refine hzero (norm_eq_zero.1 (le_antisymm (ge_of_tendsto' (tendsto_er (el L S) v) fun m => ?_) (norm_nonneg v)))
    refine le_of_tendsto hv.norm ?_
    filter_upwards [ht, hg, hnt m] with k ⟨h5, b, h6⟩ h7 h9
    have h10 : ‖pp (el L S) (n k) (a k) v - pp (el L S) m ⊥ v‖ ≤ er (el L S) m v := by
      rw [h6]
      exact rate_lab h9 h5 b (fun d hs' c => cm_bad L S _ d c hs' b h7) v
    rwa [pp_apply (el L S) m ⊥, sp_bot, map_zero, sub_zero] at h10

end FinInv.TreeL
