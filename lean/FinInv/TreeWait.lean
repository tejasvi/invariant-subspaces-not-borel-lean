import FinInv.TreeLaw
import FinInv.SpaceHRun

/-!
# A set of nodes without an infinite branch gives no invariant subspace

The notation is that of `FinInv/TreeLaw.lean` and `FinInv/GenRun.lean`. This belongs to T. S. Tomar, "Operators with
invariant subspaces do not form a Borel set", Lemma 5.4 (waiting nodes) and Section 6.

* `comp_bad`, `comp_born`, `comp_two`: the compression to `E_m` of the projection of a label `(t, b)` of a later
  level. It is close to `0` if `t` is not good, to the projection of `(m, false)` if `t` is good and `rn m t = m`, and
  to the mean of the projections of the two labels of `rn m t` if `t` is good and `rn m t < m`.
* `exists_split`: let `a` and `a'` be elements of a finite lattice with `a ∧ a' = 0`, and let `p`, `p'` be the
  projections onto the lower spaces. Every vector is of the form `(1 - p)g + (1 - p')g'` with bounds for `g` and `g'`.
* `wait_le`: let `t` be good and `t < n`, `n` even, and let `u ∈ E_{n+d}` be close to its projections for both labels
  of `t`. Then the projection of `u` to `E_n` is small. In every copy of `E_n` the two labels of `t` have the two
  labels of `t` as ancestors. The vectors of `E_n` are written as in `exists_split`, in every copy with the suitable
  order. This is a dual form of the proof of the paper.
* `sq_le_of_cluster`: if `Q_k v → v` and if the compressions of `Q_k` to `E_m` satisfy a bound, then `v` satisfies it.
* `branch_of_unbounded`: a compatible sequence of nodes that is not bounded gives an infinite branch.
* `eq_zero_of_cluster`: suppose that `S` has no infinite branch, and let `a_k ∈ L_{n_k}` be a cluster for `v` and `w`
  as in `exists_cluster`. Then `v = 0` or `w = 0`. An ultrafilter takes the place of the subsequence in the paper. If
  `a_k = 0` or if the nodes of the labels `a_k` are not good, then `v = 0`; if `a_k = 1`, then `w = 0`. Otherwise the
  nodes `rn m t_k` are constant for large `m`, and `wait_le` gives `v = 0`.
* `lat_of_not_branch`: so the only closed invariant subspaces of `fT S` are `0` and `ℓ²`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Tree

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Gen Classical Polynomial Filter Topology

/-! ### The compressions -/

section Comp

variable (S : ℕ → Bool) {m N t : ℕ} (hN : m < N) (ht : t ≤ N) (b : Bool) (x y : ((gt S).lv m).E)
include hN

theorem comp_bad (h : ¬ Good S t) :
    ‖(inner ℂ (io (eg S) m y) (pp (eg S) N (lab S N t ht b) (io (eg S) m x)) : ℂ)‖ ≤ 4 * (gt S).lam m * ‖x‖ * ‖y‖ := by
  obtain ⟨d, rfl⟩ : ∃ d, N = m + d + 1 := ⟨N - m - 1, by omega⟩
  have h1 := mean_near m (eg S) (d + 1) (lab S (m + d + 1) t ht b) x y
  rw [Finset.sum_eq_zero fun c _ => by rw [cm_bad S m d c ht b h, sp_bot, inner_zero_right], mul_zero, sub_zero] at h1
  exact h1

theorem comp_born (h : Good S t) (hm : rn m t = m) :
    ‖(inner ℂ (io (eg S) m y) (pp (eg S) N (lab S N t ht b) (io (eg S) m x)) : ℂ) -
      inner ℂ y (sp (gt S) m (sgn m) (lab S m m le_rfl false) x)‖ ≤ 4 * (gt S).lam m * ‖x‖ * ‖y‖ := by
  obtain ⟨d, rfl⟩ : ∃ d, N = m + d + 1 := ⟨N - m - 1, by omega⟩
  have h1 := mean_near m (eg S) (d + 1) (lab S (m + d + 1) t ht b) x y
  have hc : ((Fintype.card (GT.Cp (gt S) m (d + 1)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (card_cp_pos (gt S) m (d + 1)).ne'
  rw [Finset.sum_congr rfl fun c _ => by rw [cm_born S m d c ht b h hm], Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Complex.ofReal_natCast, inv_mul_cancel_left₀ hc] at h1
  exact h1

theorem comp_two (h : Good S t) (hm : rn m t < m) :
    ‖(inner ℂ (io (eg S) m y) (pp (eg S) N (lab S N t ht b) (io (eg S) m x)) : ℂ) -
      1 / 2 * (inner ℂ y (sp (gt S) m (sgn m) (lab S m (rn m t) (rn_le m t) false) x) +
        inner ℂ y (sp (gt S) m (sgn m) (lab S m (rn m t) (rn_le m t) true) x))‖ ≤ 4 * (gt S).lam m * ‖x‖ * ‖y‖ := by
  obtain ⟨d, rfl⟩ : ∃ d, N = m + d + 1 := ⟨N - m - 1, by omega⟩
  have h1 := mean_near m (eg S) (d + 1) (lab S (m + d + 1) t ht b) x y
  have hc : ((Fintype.card (GT.Cp (gt S) m (d + 1)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (card_cp_pos (gt S) m (d + 1)).ne'
  have h2 := sum_cm S m (fun a => inner ℂ y (sp (gt S) m (sgn m) a x)) d ht b h hm
  have h3 : ((Fintype.card (GT.Cp (gt S) m (d + 1)) : ℝ) : ℂ)⁻¹ * ∑ c, inner ℂ y (sp (gt S) m (sgn m)
      (GT.cm (gt S) m (d + 1) c (lab S (m + d + 1) t ht b)) x) =
      1 / 2 * (inner ℂ y (sp (gt S) m (sgn m) (lab S m (rn m t) (rn_le m t) false) x) +
        inner ℂ y (sp (gt S) m (sgn m) (lab S m (rn m t) (rn_le m t) true) x)) := by
    refine (congrArg _ h2).trans ?_
    rw [← Complex.ofReal_natCast, div_mul_eq_mul_div, mul_div_assoc, inv_mul_cancel_left₀ hc]
    ring
  rw [← h3]
  exact h1

end Comp

/-! ### The two labels of a waiting node -/

/-- **The decomposition.** -/
theorem exists_split {R : GT {0}} {n : ℕ} (hn : Even n) {a a' : R.P n} (ha : ∀ c, c ≤ a → c ≤ a' → c = ⊥)
    (x : (R.lv n).E) :
    ∃ g g' : (R.lv n).E, ‖g‖ ≤ (1 + ∑ p, ‖(R.lv n).lev.pr p‖) * ‖x‖ ∧ ‖g'‖ ≤ (1 + ∑ p, ‖(R.lv n).lev.pr p‖) * ‖x‖ ∧
      x = (g - sp R n (sgn n) a g) + (g' - sp R n (sgn n) a' g') := by
  have _ : CompleteSpace (R.lv n).E := FiniteDimensional.complete ℂ _
  have hs : sgn n = false := decide_eq_false (not_not.2 hn)
  let G : Finset (Om (R.P n)) → (R.lv n).E →L[ℂ] (R.lv n).E := fun s => ∑ p ∈ s, (R.lv n).lev.pr p
  have hG : ∀ s, ‖ContinuousLinearMap.adjoint (G s) x‖ ≤ (1 + ∑ p, ‖(R.lv n).lev.pr p‖) * ‖x‖ := fun s => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    rw [LinearIsometryEquiv.norm_map]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun _ _ _ => norm_nonneg _).trans (by linarith))
  -- a projection of the label is annihilated by the rows that are not below it
  have hz : ∀ (s : Finset (Om (R.P n))) (c : R.P n), (∀ p ∈ s, ¬ p.1.1 ≤ c) → ∀ y, G s (sp R n (sgn n) c y) = 0 := by
    intro s c hc y
    change (∑ p ∈ s, (R.lv n).lev.pr p) _ = 0
    rw [sum_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h1 : sp R n (sgn n) c y ∈ bl (R.lv n).lev (Sel (sgn n) c) := selProj_mem _ _ _
    refine h1 p ?_
    rw [hs]
    exact hc p hp
  obtain ⟨s, hsd⟩ : ∃ s : Finset (Om (R.P n)), s = Finset.univ.filter fun p => ¬ p.1.1 ≤ a := ⟨_, rfl⟩
  have h1 : ∀ p ∈ s, ¬ p.1.1 ≤ a := fun p hp => by
    rw [hsd] at hp
    exact (Finset.mem_filter.1 hp).2
  have h2 : ∀ p ∈ sᶜ, ¬ p.1.1 ≤ a' := fun p hp h3 => by
    have h4 : p.1.1 ≤ a := by
      by_contra h5
      refine (Finset.mem_compl.1 hp) ?_
      rw [hsd]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h5⟩
    exact p.2 (by rw [ha _ h4 h3]; exact bot_le)
  refine ⟨ContinuousLinearMap.adjoint (G s) x, ContinuousLinearMap.adjoint (G sᶜ) x, hG _, hG _,
    ext_inner_right ℂ fun y => ?_⟩
  have h3 : ∀ (s' : Finset (Om (R.P n))) (c : R.P n), (∀ p ∈ s', ¬ p.1.1 ≤ c) →
      inner ℂ (ContinuousLinearMap.adjoint (G s') x - sp R n (sgn n) c (ContinuousLinearMap.adjoint (G s') x)) y =
        (inner ℂ x (G s' y) : ℂ) := fun s' c hc => by
    rw [inner_sub_left, inner_sp, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      hz s' c hc, inner_zero_right, sub_zero]
  rw [inner_add_left, h3 s a h1, h3 sᶜ a' h2, ← inner_add_right]
  refine congrArg _ ?_
  change y = (∑ p ∈ s, (R.lv n).lev.pr p) y + (∑ p ∈ sᶜ, (R.lv n).lev.pr p) y
  rw [← _root_.add_apply, Finset.sum_add_sum_compl, (R.lv n).lev.sum_pr]
  rfl

variable (S : ℕ → Bool)

theorem lab_inf {n t : ℕ} (h : t ≤ n) (c : (gt S).P n) (h1 : c ≤ lab S n t h false) (h2 : c ≤ lab S n t h true) :
    c = ⊥ := by
  by_contra hc
  have h3 : c = lab S n t h false := FinInv.Space.le_kin (V := Vt n) hc h1
  have h4 : c = lab S n t h true := FinInv.Space.le_kin (V := Vt n) hc h2
  exact Bool.false_ne_true (Prod.ext_iff.1 (Sum.inl.inj (h3.symm.trans h4))).2

/-- **Waiting nodes.** -/
theorem wait_le {n d t : ℕ} (hn : Even n) (ht : t < n) (hg : Good S t) (u : ((gt S).lv (n + d)).E) {w : ℝ}
    (hw : ∀ b, ‖u - sp (gt S) (n + d) (sgn (n + d)) (lab S (n + d) t (by omega) b) u‖ ≤ w) :
    ‖pj (eg S) n (io (eg S) (n + d) u)‖ ≤
      2 * (1 + ∑ p, ‖((gt S).lv n).lev.pr p‖) * (w + 4 * (gt S).lam n * ‖u‖) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 + ∑ p, ‖((gt S).lv n).lev.pr p‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hl := (gt S).lam_pos n
  rw [← hC]
  have hw0 : 0 ≤ w := (norm_nonneg _).trans (hw false)
  -- it suffices to test with vectors of `E_n`
  have key : ∀ x : ((gt S).lv n).E, ‖(inner ℂ (io (eg S) n x) (io (eg S) (n + d) u) : ℂ)‖ ≤
      2 * C * (w + 4 * (gt S).lam n * ‖u‖) * ‖x‖ := fun x => by
    obtain ⟨g, g', hg1, hg2, hx⟩ := exists_split (R := gt S) hn (lab_inf S ht.le) x
    rw [← hC] at hg1 hg2
    choose β hβ using cm_wait S n ht hg d
    obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (((√(Fintype.card (GT.Cp (gt S) n d)) : ℝ) : ℂ)⁻¹) := ⟨_, rfl⟩
    have hrn : ‖r‖ = (√(Fintype.card (GT.Cp (gt S) n d)))⁻¹ := by
      rw [hr, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    let G : Bool → ((gt S).lv n).E := fun b => if b then g' else g
    have hG : ∀ b, ‖G b‖ ≤ C * ‖x‖ := fun b => by
      cases b
      exacts [hg1, hg2]
    let f : Bool → GT.Cp (gt S) n d → ((gt S).lv n).E := fun b c => r • G (xor b (β c))
    have hf : ∀ b, ‖jl (gt S) n d (f b)‖ ≤ C * ‖x‖ := fun b =>
      norm_jl_le (gt S) n d (mul_nonneg hC0 (norm_nonneg x)) fun c => by
        change ‖r • G _‖ ≤ _
        rw [norm_smul, hrn]
        exact mul_le_mul_of_nonneg_left (hG _) (inv_nonneg.2 (Real.sqrt_nonneg _))
    let q : Bool → GT.Cp (gt S) n d → ((gt S).lv n).E := fun b c =>
      sp (gt S) n (sgn n) (GT.cm (gt S) n d c (lab S (n + d) t (by omega) b)) (f b c)
    have h1 : (jl (gt S) n d fun _ => r • x) = (jl (gt S) n d (f false) - jl (gt S) n d (q false)) +
        (jl (gt S) n d (f true) - jl (gt S) n d (q true)) := by
      rw [← map_sub, ← map_sub, ← map_add]
      refine congrArg _ (funext fun c => ?_)
      change r • x = (f false c - q false c) + (f true c - q true c)
      have h2 : ∀ b, f b c - q b c = r • (G (xor b (β c)) - sp (gt S) n (sgn n) (lab S n t ht.le (xor b (β c)))
          (G (xor b (β c)))) := fun b => by
        change r • G _ - sp (gt S) n (sgn n) (GT.cm (gt S) n d c (lab S (n + d) t _ b)) (r • G _) = _
        rw [hβ c b, map_smul, smul_sub]
      rw [h2, h2, ← smul_add]
      refine congrArg _ (hx.trans ?_)
      cases β c
      · rfl
      · exact add_comm _ _
    have h3 : ∀ b, ‖(inner ℂ (jl (gt S) n d (f b) - jl (gt S) n d (q b)) u : ℂ)‖ ≤
        C * ‖x‖ * (w + 4 * (gt S).lam n * ‖u‖) := fun b => by
      have h4 := sp_jl (R := gt S) n d (lab S (n + d) t (by omega) b) (f b)
      obtain ⟨J, hJ⟩ : ∃ J, J = jl (gt S) n d (f b) := ⟨_, rfl⟩
      obtain ⟨P, hP⟩ : ∃ P, P = sp (gt S) (n + d) (sgn (n + d)) (lab S (n + d) t (by omega) b) := ⟨_, rfl⟩
      have h5 : (inner ℂ (jl (gt S) n d (f b) - jl (gt S) n d (q b)) u : ℂ) =
          inner ℂ J (u - P u) + inner ℂ (P J - jl (gt S) n d (q b)) u := by
        rw [inner_sub_right, hP, ← inner_sp, ← hJ, inner_sub_left, inner_sub_left]
        ring
      rw [← hJ, ← hP] at h4
      have hJ1 : ‖J‖ ≤ C * ‖x‖ := hJ ▸ hf b
      have h6 := (norm_inner_le_norm (𝕜 := ℂ) J (u - P u)).trans
        (mul_le_mul hJ1 (hP ▸ hw b) (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg x)))
      have h7 := (norm_inner_le_norm (𝕜 := ℂ) (P J - jl (gt S) n d (q b)) u).trans
        (mul_le_mul_of_nonneg_right (h4.trans (mul_le_mul_of_nonneg_left hJ1 (by positivity))) (norm_nonneg u))
      rw [h5]
      refine (norm_add_le _ _).trans ((add_le_add h6 h7).trans (le_of_eq ?_))
      ring
    rw [← io_jl n (eg S) x d, (io (eg S) (n + d)).inner_map_map, ← hr, h1, inner_add_left]
    refine (norm_add_le _ _).trans ((add_le_add (h3 false) (h3 true)).trans (le_of_eq ?_))
    ring
  obtain ⟨y, hy⟩ : ∃ y, y = pj (eg S) n (io (eg S) (n + d) u) := ⟨_, rfl⟩
  have h1 := key y
  rw [← inner_pj, ← hy, inner_self_eq_norm_sq_to_K, norm_pow] at h1
  have h2 : ‖((‖y‖ : ℝ) : ℂ)‖ = ‖y‖ := Complex.norm_of_nonneg (norm_nonneg y)
  have h3 : ‖y‖ * ‖y‖ ≤ 2 * C * (w + 4 * (gt S).lam n * ‖u‖) * ‖y‖ := by
    refine le_trans (le_of_eq ?_) h1
    rw [← sq]
    exact (congrArg (· ^ 2) h2).symm
  rw [← hy]
  rcases (norm_nonneg y).eq_or_lt with h4 | h4
  · rw [← h4]
    positivity
  · exact le_of_mul_le_mul_right h3 h4

/-! ### Sequences of labels -/

/-- **A bound for the compressions** gives a bound for the vector. -/
theorem sq_le_of_cluster {U : Filter ℕ} [NeBot U] {Q : ℕ → ell2 →L[ℂ] ell2} (hQ : ∀ k x, ‖Q k x‖ ≤ ‖x‖) {v v' : ell2}
    (hv : Tendsto (fun k => Q k v) U (𝓝 v)) (hv' : ‖v'‖ ≤ ‖v‖) {B : ℝ}
    (hB : ∀ᶠ k in U, (inner ℂ v' (Q k v') : ℂ).re ≤ B) : ‖v‖ ^ 2 ≤ B + 2 * ‖v - v'‖ * ‖v‖ := by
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

/-- **An unbounded sequence of nodes** gives an infinite branch. -/
theorem branch_of_unbounded {ρ : ℕ → ℕ} (h1 : ∀ n, ρ n ≤ n) (h2 : ∀ n m, n ≤ m → rn n (ρ m) = ρ n)
    (h3 : ∀ n, Good S (ρ n)) (h4 : ∀ T, ∃ n, T < ρ n) : Branch S := by
  have hmono : ∀ {n m}, n ≤ m → ρ n ≤ ρ m := fun {n m} h => by
    rw [← h2 n m h]
    exact rn_le_self _ _
  -- the next node
  have h5 : ∀ T : {T // ∃ n, ρ n = T}, ∃ T' : {T // ∃ n, ρ n = T}, ∃ i, T'.1 = Nat.pair T.1 i + 1 := by
    rintro ⟨T, m, hm⟩
    have h6 := h4 T
    obtain ⟨n, hn, hmin⟩ : ∃ n, T < ρ n ∧ ∀ k < n, ¬ T < ρ k :=
      ⟨Nat.find h6, Nat.find_spec h6, fun k => Nat.find_min h6⟩
    have hn0 : 0 < ρ n := lt_of_le_of_lt (Nat.zero_le T) hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := h1 n; omega⟩
    have h7 : ρ k ≤ T := not_lt.1 (hmin k (Nat.lt_succ_self k))
    have h8 : ρ k = T := by
      refine le_antisymm h7 ?_
      rw [← hm]
      refine hmono ?_
      by_contra h9
      have h10 := hmono (show k + 1 ≤ m by omega)
      omega
    have h9 : k < ρ (k + 1) := by
      by_contra h10
      have h11 := h2 k (k + 1) (Nat.le_succ k)
      rw [rn_of_le (not_lt.1 h10)] at h11
      omega
    have h10 : par (ρ (k + 1)) = T := by
      have h11 := h2 k (k + 1) (Nat.le_succ k)
      have h12 := par_lt hn0
      have h13 := h1 (k + 1)
      rw [rn_of_lt h9, rn_of_le (by omega), h8] at h11
      exact h11
    refine ⟨⟨ρ (k + 1), k + 1, rfl⟩, (Nat.unpair (ρ (k + 1) - 1)).2, ?_⟩
    have h11 : Nat.pair T (Nat.unpair (ρ (k + 1) - 1)).2 = ρ (k + 1) - 1 := by
      rw [← h10]
      exact Nat.pair_unpair _
    change ρ (k + 1) = Nat.pair T _ + 1
    rw [h11]
    omega
  choose nx hnx using h5
  let z : ℕ → {T // ∃ n, ρ n = T} := fun k => Nat.rec ⟨ρ 0, 0, rfl⟩ (fun _ T => nx T) k
  refine ⟨fun k => (z k).1, Nat.le_zero.1 (h1 0), fun k => hnx (z k), fun k => ?_⟩
  obtain ⟨n, hn⟩ := (z k).2
  have h6 := h3 n 0
  rw [hn] at h6
  exact h6

theorem norm_sq_sub_sp {R : GT {0}} (n : ℕ) (s : Bool) (a : R.P n) (y : (R.lv n).E) :
    ‖y - sp R n s a y‖ ^ 2 = ‖y‖ ^ 2 - ‖sp R n s a y‖ ^ 2 := by
  have h6 := norm_sub_sq (𝕜 := ℂ) y (sp R n s a y)
  have h7 : RCLike.re (inner ℂ y (sp R n s a y) : ℂ) = ‖sp R n s a y‖ ^ 2 := by
    rw [norm_sq_sp, inner_sp]
    rfl
  rw [h7] at h6
  linarith

theorem tendsto_norm_pj (v : ell2) : Tendsto (fun n => ‖pj (eg S) n v‖) atTop (𝓝 ‖v‖) :=
  (tendsto_io_pj (eg S) v).norm.congr fun n => (io (eg S) n).norm_map _

theorem lam_mul_aux {l c w : ℝ} (hl : 0 ≤ l) (h : c ≤ w) (hc : 0 ≤ c) : 4 * l * c * c ≤ 4 * l * w ^ 2 := by
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc h 2) (by positivity)

theorem lim_aux {P C l w E : ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ d, P ≤ 2 * C * (√(2 * δ d) + 4 * l * w)) (hE : C * l ≤ E) (hw : 0 ≤ w) : P ≤ 8 * E * w := by
  have h8 : Tendsto (fun d => 2 * C * (√(2 * δ d) + 4 * l * w)) atTop (𝓝 (2 * C * (√(2 * 0) + 4 * l * w))) :=
    (((Real.continuous_sqrt.tendsto _).comp (hδ.const_mul 2)).add_const _).const_mul _
  have h9 := ge_of_tendsto' h8 h
  rw [mul_zero, Real.sqrt_zero, zero_add] at h9
  have h10 := mul_le_mul_of_nonneg_right hE hw
  linarith

/-- The errors on the level `m`. -/
noncomputable def dl (v : ell2) (m : ℕ) : ℝ :=
  4 * (gt S).lam m * ‖v‖ ^ 2 + 2 * ‖v - io (eg S) m (pj (eg S) m v)‖ * ‖v‖

theorem tendsto_dl (v : ell2) : Tendsto (dl S v) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m => 4 * (gt S).lam m * ‖v‖ ^ 2) atTop (𝓝 0) := by
    have h2 := ((gt S).tendsto_lam.const_mul 4).mul_const (‖v‖ ^ 2)
    rwa [mul_zero, zero_mul] at h2
  have h2 : Tendsto (fun m => ‖v - io (eg S) m (pj (eg S) m v)‖) atTop (𝓝 0) := by
    have h3 := (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_io_pj (eg S) v))
    exact h3.congr fun m => norm_sub_rev _ _
  have h3 := h1.add ((h2.const_mul 2).mul_const ‖v‖)
  rwa [mul_zero, zero_mul, add_zero] at h3

theorem norm_io_pj_le (v : ell2) (m : ℕ) : ‖io (eg S) m (pj (eg S) m v)‖ ≤ ‖v‖ := by
  rw [(io (eg S) m).norm_map]
  exact norm_pj_le (eg S) m v

theorem lam_mul_le (v : ell2) (m : ℕ) :
    4 * (gt S).lam m * ‖pj (eg S) m v‖ * ‖pj (eg S) m v‖ ≤ 4 * (gt S).lam m * ‖v‖ ^ 2 := by
  have h1 := norm_pj_le (eg S) m v
  have h2 := (gt S).lam_pos m
  generalize (gt S).lam m = l at h2 ⊢
  have hc := norm_nonneg (pj (eg S) m v)
  generalize ‖pj (eg S) m v‖ = c at h1 hc ⊢
  exact lam_mul_aux h2.le h1 hc

theorem eq_zero_of_dl {v : ell2} (h : ∀ m, ‖v‖ ^ 2 ≤ dl S v m) : v = 0 := by
  have h1 := ge_of_tendsto' (tendsto_dl S v) h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))

section Cluster

variable {U : Filter ℕ} [NeBot U] {v : ell2} {n : ℕ → ℕ} {a : ∀ k, (gt S).P (n k)}
  (hv : Tendsto (fun k => pp (eg S) (n k) (a k) v) U (𝓝 v)) (hnt : ∀ m, ∀ᶠ k in U, m < n k)
include hv hnt

/-- Labels of nodes that are not good. -/
theorem eq_zero_bad (h : ∀ᶠ k in U, ∃ t h b, a k = lab S (n k) t h b ∧ ¬ Good S t) : v = 0 := by
  refine eq_zero_of_dl S fun m => ?_
  refine sq_le_of_cluster (fun k x => norm_pp_le (eg S) (n k) (a k) x) hv (norm_io_pj_le S v m) ?_
  filter_upwards [h, hnt m] with k ⟨t, h1, b, h2, h3⟩ h4
  rw [h2]
  exact (Complex.re_le_norm _).trans ((comp_bad S h4 h1 b _ _ h3).trans (lam_mul_le S v m))

/-- Labels that belong to the same node `r` at the time `m`: the vector `P_m v` is close to its projections for both
labels of `r`. -/
theorem near_both {m r : ℕ} (hr : r < m)
    (h : ∀ᶠ k in U, ∃ t h b, a k = lab S (n k) t h b ∧ Good S t ∧ rn m t = r) (b : Bool) :
    ‖pj (eg S) m v - sp (gt S) m (sgn m) (lab S m r hr.le b) (pj (eg S) m v)‖ ≤ √(2 * dl S v m) := by
  obtain ⟨y, hy⟩ : ∃ y, y = pj (eg S) m v := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Bool → ℝ, A = fun b => ‖sp (gt S) m (sgn m) (lab S m r hr.le b) y‖ ^ 2 := ⟨_, rfl⟩
  have h6 : ‖v‖ ^ 2 ≤ (1 / 2 * (A false + A true) + 4 * (gt S).lam m * ‖v‖ ^ 2) +
      2 * ‖v - io (eg S) m (pj (eg S) m v)‖ * ‖v‖ := by
    refine sq_le_of_cluster (fun k x => norm_pp_le (eg S) (n k) (a k) x) hv (norm_io_pj_le S v m) ?_
    filter_upwards [h, hnt m] with k ⟨t, h1, b, h2, h3, h8⟩ h4
    have h9 := comp_two S h4 h1 b y y h3 (by rw [h8]; exact hr)
    rw [lab_congr S (rn_le m _) hr.le h8 (rfl : false = false),
      lab_congr S (rn_le m _) hr.le h8 (rfl : true = true)] at h9
    have h10 := (Complex.re_le_norm _).trans h9
    rw [h2, ← hy]
    have h11 : ∀ b, (inner ℂ y (sp (gt S) m (sgn m) (lab S m r hr.le b) y) : ℂ).re = A b := fun b => by
      rw [hA]
      dsimp only
      rw [norm_sq_sp, inner_sp]
    have h12 : ((1 / 2 : ℂ) * (inner ℂ y (sp (gt S) m (sgn m) (lab S m r hr.le false) y) +
        inner ℂ y (sp (gt S) m (sgn m) (lab S m r hr.le true) y))).re = 1 / 2 * (A false + A true) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.add_re, h11, h11]
    rw [Complex.sub_re, h12] at h10
    have h13 := lam_mul_le S v m
    rw [← hy] at h13
    linarith
  have h7 : ‖y‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hy ▸ norm_pj_le (eg S) m v) 2
  have h8 : ∀ b, A b ≤ ‖y‖ ^ 2 := fun b => by
    rw [hA]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sp_le _ _ _ _) 2
  refine Real.le_sqrt_of_sq_le ?_
  rw [← hy, norm_sq_sub_sp]
  have e0 := h8 false
  have e1 := h8 true
  have e2 : ‖sp (gt S) m (sgn m) (lab S m r hr.le b) y‖ ^ 2 = A b := by rw [hA]
  rw [e2]
  unfold dl
  cases b <;> linarith

end Cluster

/-- If all later projections of `v` are close to their projections for both labels of `r`, then the projection of `v` to
`E_m`, `m` even, is small. -/
theorem pj_le_of_near {v : ell2} {r m : ℕ} (hme : Even m) (hr : r < m) (hg : Good S r)
    (h : ∀ d b, ‖pj (eg S) (m + d) v - sp (gt S) (m + d) (sgn (m + d)) (lab S (m + d) r (by omega) b)
      (pj (eg S) (m + d) v)‖ ≤ √(2 * dl S v (m + d))) : ‖pj (eg S) m v‖ ≤ 8 * (1 / 2) ^ (m + 6) * ‖v‖ := by
  refine lim_aux ((tendsto_dl S v).comp (tendsto_add_atTop_nat m)) (fun d => ?_) ((gt S).kap m) (norm_nonneg v)
  have h8 := wait_le S (d := d) hme hr hg (pj (eg S) (m + d) v) (h d)
  rw [pj_pj (eg S) (Nat.le_add_right m d)] at h8
  have hl := (gt S).lam_pos m
  have hv := norm_pj_le (eg S) (m + d) v
  have hC0 : 0 ≤ 1 + ∑ p, ‖((gt S).lv m).lev.pr p‖ :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  change _ ≤ 2 * _ * (√(2 * dl S v (d + m)) + _)
  rw [add_comm d m]
  generalize 1 + ∑ p, ‖((gt S).lv m).lev.pr p‖ = C at h8 hC0 ⊢
  generalize (gt S).lam m = l at h8 hl ⊢
  generalize ‖pj (eg S) (m + d) v‖ = c at h8 hv
  refine h8.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left hv (by positivity)

theorem eq_zero_of_pj {v : ell2} {T : ℕ} (h : ∀ m, Even m → T < m → ‖pj (eg S) m v‖ ≤ 8 * (1 / 2) ^ (m + 6) * ‖v‖) :
    v = 0 := by
  have h7 : Tendsto (fun k => ‖pj (eg S) (2 * k) v‖) atTop (𝓝 ‖v‖) :=
    (tendsto_norm_pj S v).comp (tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id)
  have h8 : Tendsto (fun k : ℕ => 8 * (1 / 2 : ℝ) ^ (2 * k + 6) * ‖v‖) atTop (𝓝 0) := by
    have h9 : Tendsto (fun k : ℕ => 2 * k + 6) atTop atTop :=
      tendsto_atTop_mono (fun k => show k ≤ 2 * k + 6 by omega) tendsto_id
    have h10 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp h9
    have h11 := (h10.const_mul 8).mul_const ‖v‖
    rwa [mul_zero, zero_mul] at h11
  have h9 : ‖v‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto h7 h8 ?_
    filter_upwards [eventually_gt_atTop T] with k hk
    exact h (2 * k) (even_two_mul k) (by omega)
  exact norm_eq_zero.1 (le_antisymm h9 (norm_nonneg v))

/-- The node at a fixed time is constant along an ultrafilter. -/
theorem exists_const (U : Ultrafilter ℕ) (t : ℕ → ℕ) (m : ℕ) : ∃ r, ∀ᶠ k in (U : Filter ℕ), rn m (t k) = r := by
  obtain ⟨r, hr⟩ := (U.map fun k => (⟨rn m (t k), Nat.lt_succ_of_le (rn_le _ _)⟩ : Fin (m + 1))).eq_pure_of_finite
  refine ⟨r, ?_⟩
  have h1 : {r} ∈ (U.map fun k => (⟨rn m (t k), Nat.lt_succ_of_le (rn_le _ _)⟩ : Fin (m + 1))) := by
    rw [hr]
    exact Set.mem_singleton r
  filter_upwards [Ultrafilter.mem_map.1 h1] with k hk
  exact congrArg Fin.val (Set.mem_singleton_iff.1 hk)

/-- Labels of good nodes. -/
theorem eq_zero_good (hS : ¬ Branch S) {U : Ultrafilter ℕ} {v : ell2} {n : ℕ → ℕ} {a : ∀ k, (gt S).P (n k)}
    (hv : Tendsto (fun k => pp (eg S) (n k) (a k) v) (U : Filter ℕ) (𝓝 v))
    (hnt : ∀ m, ∀ᶠ k in (U : Filter ℕ), m < n k) {t : ℕ → ℕ}
    (h : ∀ᶠ k in (U : Filter ℕ), ∃ h b, a k = lab S (n k) (t k) h b ∧ Good S (t k)) : v = 0 := by
  choose ρ hρ using exists_const U t
  have r1 : ∀ m, ρ m ≤ m := fun m => by
    obtain ⟨k, hk⟩ := (hρ m).exists
    exact hk ▸ rn_le _ _
  have r2 : ∀ m m', m ≤ m' → rn m (ρ m') = ρ m := fun m m' h => by
    obtain ⟨k, hk, hk'⟩ := ((hρ m).and (hρ m')).exists
    rw [← hk', rn_rn h, hk]
  have r3 : ∀ m, Good S (ρ m) := fun m => by
    obtain ⟨k, hk, -, -, -, hk'⟩ := ((hρ m).and h).exists
    exact hk ▸ good_rn m hk'
  obtain ⟨T, hT⟩ : ∃ T, ∀ m, ρ m ≤ T := by
    by_contra hcon
    push Not at hcon
    exact hS (branch_of_unbounded S r1 r2 r3 hcon)
  have r4 : ∀ m, T ≤ m → ρ m = ρ T := fun m hm => by
    rw [← r2 T m hm, rn_of_le (hT m)]
  refine eq_zero_of_pj S (T := T) fun m hme hTm => ?_
  refine pj_le_of_near S hme (lt_of_le_of_lt (hT T) hTm) (r3 T) fun d b => ?_
  refine near_both S hv hnt (lt_of_le_of_lt (hT T) (by omega)) ?_ b
  filter_upwards [h, hρ (m + d)] with k ⟨h1, b, h2, h3⟩ h4
  exact ⟨t k, h1, b, h2, h3, h4.trans (r4 _ (by omega))⟩

/-- **No cluster** without an infinite branch. -/
theorem eq_zero_of_cluster (hS : ¬ Branch S) {v w : ell2} {n : ℕ → ℕ} {a : ∀ k, (gt S).P (n k)} (hn : ∀ k, k ≤ n k)
    (hv : Tendsto (fun k => pp (eg S) (n k) (a k) v) atTop (𝓝 v))
    (hw : Tendsto (fun k => pp (eg S) (n k) (a k) w) atTop (𝓝 0)) : v = 0 ∨ w = 0 := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, U = hyperfilter ℕ := ⟨_, rfl⟩
  have hUt : (U : Filter ℕ) ≤ atTop := hU ▸ Nat.hyperfilter_le_atTop
  have hv := hv.mono_left hUt
  have hw := hw.mono_left hUt
  have hnt : ∀ m, ∀ᶠ k in (U : Filter ℕ), m < n k := fun m =>
    hUt ((eventually_gt_atTop m).mono fun k hk => hk.trans_le (hn k))
  have hall : ∀ᶠ k in (U : Filter ℕ), a k = ⊥ ∨ a k = ⊤ ∨ ∃ t h b, a k = lab S (n k) t h b :=
    Eventually.of_forall fun k => exists_lab S (a k)
  rcases Ultrafilter.eventually_or.1 hall with h | h
  · -- the element `0`
    left
    refine tendsto_nhds_unique hv (tendsto_const_nhds.congr' ?_)
    filter_upwards [h] with k hk
    rw [hk, pp_apply, sp_bot, map_zero]
  rcases Ultrafilter.eventually_or.1 h with h | h
  · -- the element `1`
    right
    refine tendsto_nhds_unique (((tendsto_io_pj (eg S) w).comp (tendsto_atTop_mono hn tendsto_id)).mono_left hUt)
      (hw.congr' ?_)
    filter_upwards [h] with k hk
    rw [hk, pp_apply, sp_top]
    rfl
  left
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, ∀ᶠ k in (U : Filter ℕ), ∃ h b, a k = lab S (n k) (t k) h b := by
    refine ⟨fun k => if h : ∃ t h b, a k = lab S (n k) t h b then h.choose else 0, ?_⟩
    filter_upwards [h] with k hk
    rw [dite_eq_left hk]
    exact hk.choose_spec
  have hg : ∀ᶠ k in (U : Filter ℕ), Good S (t k) ∨ ¬ Good S (t k) := Eventually.of_forall fun k => Classical.em _
  rcases Ultrafilter.eventually_or.1 hg with hg | hg
  · refine eq_zero_good S hS hv hnt (t := t) ?_
    filter_upwards [ht, hg] with k ⟨h1, b, h2⟩ h3
    exact ⟨h1, b, h2, h3⟩
  · refine eq_zero_bad S hv hnt ?_
    filter_upwards [ht, hg] with k ⟨h1, b, h2⟩ h3
    exact ⟨t k, h1, b, h2, h3⟩

/-- **No invariant subspace** without an infinite branch. -/
theorem lat_of_not_branch (hS : ¬ Branch S) : fT S ∉ HasInv := by
  rintro ⟨M, hM, h0, h1⟩
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff M).1 h0
  have hMc : IsClosed (M : Set ell2) := hM.1
  have h2 : Mᗮ ≠ ⊥ := fun h => h1 (by
    have h3 := (Submodule.topologicalClosure_eq_top_iff (K := M)).2 h
    rwa [hMc.submodule_topologicalClosure_eq] at h3)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 h2
  have h3 : ∀ q : ℂ[X], aeval (fT S) q v ∈ M := fun q => by
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, _root_.add_apply]
      exact M.add_mem hp hq
    | monomial k c =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_apply]
      refine M.smul_mem _ ?_
      induction k with
      | zero => exact hv
      | succ k ih =>
        rw [pow_succ']
        exact hM.2 _ ih
  obtain ⟨n, a, h4, h5, h6⟩ := exists_cluster (eg S) (v := v) (w := w) fun q =>
    (Submodule.mem_orthogonal' _ _).1 hw _ (h3 q)
  rcases eq_zero_of_cluster S hS h4 h5 h6 with h | h
  exacts [hv0 h, hw0 h]

end FinInv.Tree
