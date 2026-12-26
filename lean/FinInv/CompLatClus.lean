import FinInv.CompLatProj

/-!
# Limits of lower and upper spaces, intersections and sums

The notation is that of `FinInv/CompLatProj.lean`. This is Lemma 6.3 and Proposition 6.4 of T. S. Tomar, "Compact
lattices of invariant subspaces", version 3.

* `level_clus`: let `v' ∈ E_m` be almost in the lower or upper space of `L ∈ ℒ_{n+1}`, and `w' ∈ E_m` almost orthogonal
  to it, `n > m`. By Lemma 6.1 the projection of `v'` onto this space is close to the vector with the components
  `|K|^{-1/2} P_κ v'` with `P_κ` the projection for the point `c_{L,κ}`. The mean of the numbers
  `‖v' - P_κ v'‖² + ‖P_κ w'‖²` is small, and hence this number is small for some `κ`. For this `κ` the point
  `c = c_{L,κ}` has the properties `P_c v' ≈ v'` and `P_c w' ≈ 0`, and by (P3) it is almost below (above) every `z` with
  `L ≤ ⟨z⟩_t` (`⟨z⟩_t ≤ L`).
* `exists_clus`: **Lemma 6.3**. Let `L_j ∈ ℒ_{ψ(j)}` with `ψ(j) → ∞`, and let the projections of `v` and `w` onto the
  lower or upper spaces of the `L_j` converge to `v` and `0`. A limit `c` of the points above for errors that tend to
  `0` satisfies `P_c v = v`, `P_c w = 0`, `c ≤ z` if every `L_j` is below some `⟨z⟩_t`, and `z ≤ c` if every `L_j` is
  above some `⟨z⟩_t`.
* `mem_Hz_inf`, `Pz_sup`: **Proposition 6.4**, the inclusions that do not follow from `Hz_mono`; for sums in the form:
  if `w ⊥ H_a` and `w ⊥ H_b`, then `w ⊥ H_{a ∨ b}`. For `v` in `H_a` and `H_b` take the lower spaces of
  `L_n = a_n⁺ ⊓ b_n⁺` for even `n`, and for `w` orthogonal to `H_a` and `H_b` the upper spaces of `L_n = a_n⁻ ⊔ b_n⁻`
  for odd `n`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Filter Topology FinInv.Base0 FinInv.Q81 ISP ISP.Base41 Classical

universe u

/-- If the means of `‖f i‖²` and `‖g i‖²` have a sum at most `c`, there is an index at which the sum is at most `c`. -/
theorem exists_index {ι E : Type} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f g : ι → E}
    {c : ℝ} (h : ‖cp f‖ ^ 2 + ‖cp g‖ ^ 2 ≤ c) : ∃ i, ‖f i‖ ^ 2 + ‖g i‖ ^ 2 ≤ c := by
  by_contra hcon
  push Not at hcon
  have hA : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [norm_sq_cp, norm_sq_cp, ← mul_add, ← Finset.sum_add_distrib, inv_mul_le_iff₀ hA] at h
  have h1 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i (_ : i ∈ Finset.univ) => hcon i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  exact absurd h (not_le_of_gt h1)

section Blocks

variable {P E : Type} [Lattice P] [BoundedOrder P] [Fintype P] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ} (h : IsLevel S v d)

/-- The distance from the space of `a`, if the other blocks of `x` are small. -/
theorem norm_sub_selProj_le_of {s : Bool} {a : P} {x : E} {c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ p, ¬ Sel s a p → ‖h.pr p x‖ ≤ ‖h.pr p‖ * c) :
    ‖x - selProj h s a x‖ ≤ (1 + ∑ p, ‖h.pr p‖) * c := by
  obtain ⟨y, hy⟩ : ∃ y, y = ∑ p, if Sel s a p then h.pr p x else 0 := ⟨_, rfl⟩
  have h1 : y ∈ bl h (Sel s a) := by
    rw [hy]
    refine Submodule.sum_mem _ fun p _ => ?_
    split_ifs with hp
    · intro q hq
      exact h.pr_ne (fun h2 => hq (by rw [h2]; exact hp)) x
    · exact Submodule.zero_mem _
  have h2 : ‖x - y‖ ≤ ∑ p, ‖h.pr p‖ * c := by
    have h3 : x - y = ∑ p, if Sel s a p then 0 else h.pr p x := by
      rw [hy]
      nth_rw 1 [← h.sum_pr_apply x]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · exact sub_self _
      · exact sub_zero _
    rw [h3]
    refine norm_sum_le_of_le _ fun p _ => ?_
    split_ifs with hp
    · rw [norm_zero]
      positivity
    · exact hx p hp
  have h3 : x - selProj h s a x = (x - y) - selProj h s a (x - y) := by
    rw [map_sub, selProj_of_mem h h1]
    abel
  rw [h3]
  refine (norm_sub_selProj_le h a _).trans (h2.trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hc

/-- The norm of the projection onto the space of `a`, if `x` is almost orthogonal to its blocks. -/
theorem norm_selProj_le_of {s : Bool} {a : P} {x : E} {c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ p, Sel s a p → ∀ g, h.pr p g = g → ‖inner ℂ g x‖ ≤ c * ‖g‖) :
    ‖selProj h s a x‖ ≤ (1 + ∑ p, ‖h.pr p‖) * c := by
  obtain ⟨g, hg⟩ : ∃ g, g = selProj h s a x := ⟨_, rfl⟩
  have hgm : g ∈ bl h (Sel s a) := hg ▸ selProj_mem h a x
  rw [← hg]
  have h1 : inner ℂ g x = inner ℂ g g := by
    have h2 := inner_selProj h s a g x
    rw [selProj_of_mem h hgm, ← hg] at h2
    exact h2
  have h3 : ‖g‖ ^ 2 ≤ (∑ p, ‖h.pr p‖ * c) * ‖g‖ := by
    have h4 : ‖(inner ℂ g x : ℂ)‖ = ‖g‖ ^ 2 := by
      rw [h1, inner_self_eq_norm_sq_to_K, norm_pow]
      exact congrArg (· ^ 2) (Complex.norm_of_nonneg (norm_nonneg g))
    rw [← h4]
    nth_rw 1 [← h.sum_pr_apply g]
    rw [sum_inner, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun p _ => ?_
    by_cases hp : Sel s a p
    · refine (hx p hp _ (h.pr_idem p g)).trans ?_
      have h5 := (h.pr p).le_opNorm g
      calc c * ‖h.pr p g‖ ≤ c * (‖h.pr p‖ * ‖g‖) := mul_le_mul_of_nonneg_left h5 hc
        _ = ‖h.pr p‖ * c * ‖g‖ := by ring
    · rw [hgm p hp, inner_zero_left, norm_zero]
      positivity
  have h6 : ‖g‖ ≤ ∑ p, ‖h.pr p‖ * c := by
    rcases (norm_nonneg g).eq_or_lt with h0 | h0
    · rw [← h0]
      exact Finset.sum_nonneg fun p _ => by positivity
    · rw [sq] at h3
      exact le_of_mul_le_mul_right h3 h0
  refine h6.trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hc

end Blocks

section Limits

variable {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] {χ : ℕ → X → ℝ} [hχ : Fact (IsDetermining χ)]
  {Sig : Set ℂ} {ζ : ℕ → ℂ} {R : Run χ Sig ζ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (e : Emt R.tw H)

/-- One element of a lattice `ℒ_N`. -/
theorem level_clus {m N : ℕ} (hN : m + 2 ≤ N) {ε : ℝ} (hlam : R.lam (N - 1) ^ 2 ≤ ε) (s : Bool) (L : R.lat N)
    {v w : (R.st m).lv.E} (hv : 32 * R.lam m * ‖v‖ < ε) (hw : 32 * R.lam m * ‖w‖ < ε)
    (hv' : ‖pl e N s L (io e m v) - io e m v‖ ≤ 3 * ε) (hw' : ‖pl e N s L (io e m w)‖ ≤ 2 * ε) :
    ∃ c, ‖Pz e c (io e m v) - io e m v‖ ≤ 6 * ε ∧ ‖Pz e c (io e m w)‖ ≤ 6 * ε ∧
      ∀ z t, (L ≤ R.pt N t z → Below χ ε c z) ∧ (R.pt N t z ≤ L → Below χ ε z c) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hlam' : R.lam n ^ 2 ≤ ε := hlam
  have hmn : m + 1 ≤ n := by omega
  have hl := R.lam_anti (show m ≤ n by omega)
  obtain ⟨v', hv1⟩ := exists_lift e (show m ≤ n by omega) v
  obtain ⟨w', hw1⟩ := exists_lift e (show m ≤ n by omega) w
  have hvn : ‖v'‖ = ‖v‖ := by rw [← (io e n).norm_map, hv1, (io e m).norm_map]
  have hwn : ‖w'‖ = ‖w‖ := by rw [← (io e n).norm_map, hw1, (io e m).norm_map]
  have hv2 := level_point n s L v'
  have hw2 := level_point n s L w'
  have hv3 : 4 * R.lam n * ‖v'‖ ≤ ε := by
    rw [hvn]
    have h1 := mul_le_mul_of_nonneg_right hl (norm_nonneg v)
    have h2 := mul_nonneg (R.lam_pos m).le (norm_nonneg v)
    linarith
  have hw3 : 4 * R.lam n * ‖w'‖ ≤ ε := by
    rw [hwn]
    have h1 := mul_le_mul_of_nonneg_right hl (norm_nonneg w)
    have h2 := mul_nonneg (R.lam_pos m).le (norm_nonneg w)
    linarith
  rw [← hv1, ← io_J e n v', pl_io, ← map_sub, (io e (n + 1)).norm_map] at hv'
  rw [← hw1, ← io_J e n w', pl_io, (io e (n + 1)).norm_map] at hw'
  obtain ⟨p, hp⟩ : ∃ p : Bool × (R.sp n).A → (R.st n).lv.E →L[ℂ] (R.st n).lv.E, p = fun i =>
    selProj (R.st n).lv.lev (sgn n) (R.pt n ((R.sp n).t i.2) ((R.sp n).c L i.2)) := ⟨_, rfl⟩
  have hv4 : ‖cp fun i => v' - p i v'‖ ≤ 4 * ε := by
    have h1 : ‖cp fun i => v' - p i v'‖ = ‖R.J n v' - (R.sp n).V (cp fun i => p i v')‖ := by
      rw [← cp_sub, ← (R.sp n).V.norm_map, map_sub]
      rfl
    rw [h1]
    rw [hp]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (selProj (R.st (n + 1)).lv.lev s L (R.J n v')) _).trans ?_
    rw [norm_sub_rev (R.J n v')]
    linarith
  have hw4 : ‖cp fun i => p i w'‖ ≤ 3 * ε := by
    rw [← (R.sp n).V.norm_map, hp]
    refine (norm_le_norm_add_norm_sub _ _).trans ((add_le_add hw' (hw2.trans hw3)).trans (by linarith))
  have hε : 0 ≤ ε := le_trans (sq_nonneg _) hlam'
  obtain ⟨i, hi⟩ := exists_index (f := fun i => v' - p i v') (g := fun i => p i w') (c := (5 * ε) ^ 2) (by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hv4 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hw4 2
    linarith)
  have hv5 : ‖v' - p i v'‖ ≤ 5 * ε := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 ?_
    have h1 := sq_nonneg ‖p i w'‖
    linarith
  have hw5 : ‖p i w'‖ ≤ 5 * ε := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 ?_
    have h1 := sq_nonneg ‖v' - p i v'‖
    linarith
  have h1 : ∀ (x : (R.st m).lv.E) (x' : (R.st n).lv.E), io e n x' = io e m x →
      ‖Pz e ((R.sp n).c L i.2) (io e m x) - io e n (p i x')‖ ≤ 16 * R.lam m * ‖x‖ := fun x x' hx => by
    have h2 := norm_Pz_sub_le e hmn ((R.sp n).t i.2) ((R.sp n).c L i.2) x
    unfold pp at h2
    nth_rw 2 [← hx] at h2
    rw [pl_io] at h2
    rw [hp]
    exact h2
  refine ⟨(R.sp n).c L i.2, ?_, ?_, fun z t => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (io e n (p i v')) _).trans ?_
    have h2 := h1 v v' hv1
    have h3 : ‖io e n (p i v') - io e m v‖ ≤ 5 * ε := by
      rw [← hv1, ← map_sub, (io e n).norm_map, norm_sub_rev]
      exact hv5
    have h4 := mul_nonneg (R.lam_pos m).le (norm_nonneg v)
    linarith
  · have h2 := h1 w w' hw1
    have h3 := norm_le_norm_add_norm_sub (io e n (p i w')) (Pz e ((R.sp n).c L i.2) (io e m w))
    rw [norm_sub_rev, (io e n).norm_map] at h3
    have h4 := mul_nonneg (R.lam_pos m).le (norm_nonneg w)
    linarith
  · exact (((R.sp n).p3 L z t).1 h2 i.2).mono hlam'
  · exact (((R.sp n).p3 L z t).2 h2 i.2).mono hlam'

section Seq

variable {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) (L : ∀ j, R.lat (ψ j)) (s : ℕ → Bool) {v w : H}
  (hv : Tendsto (fun j => pl e (ψ j) (s j) (L j) v) atTop (𝓝 v))
  (hw : Tendsto (fun j => pl e (ψ j) (s j) (L j) w) atTop (𝓝 0))
include hψ hv hw

/-- One error. -/
theorem exists_clus_eps {ε : ℝ} (hε : 0 < ε) : ∃ c, ‖Pz e c v - v‖ ≤ 8 * ε ∧ ‖Pz e c w‖ ≤ 8 * ε ∧
    (∀ z, (∀ j, ∃ t, L j ≤ R.pt (ψ j) t z) → Below χ ε c z) ∧
      ∀ z, (∀ j, ∃ t, R.pt (ψ j) t z ≤ L j) → Below χ ε z c := by
  obtain ⟨m₁, -, v₁, hv1, hv2⟩ := exists_approx e v hε 0
  obtain ⟨m, hm, w', hw1, hw2⟩ := exists_approx e w hε m₁
  obtain ⟨v', hv'⟩ := exists_lift e hm v₁
  have hv3 : 32 * R.lam m * ‖v'‖ < ε := by
    refine lt_of_le_of_lt ?_ hv1
    rw [← (io e m).norm_map, hv', (io e m₁).norm_map]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (R.lam_anti hm) (by norm_num)) (norm_nonneg _)
  rw [← hv'] at hv2
  have hl : ∀ᶠ j in atTop, R.lam (ψ j - 1) ^ 2 ≤ ε := by
    have h1 : Tendsto (fun n => R.lam n ^ 2) atTop (𝓝 0) := by
      have h2 := R.tendsto_lam.pow 2
      rwa [zero_pow two_ne_zero] at h2
    exact ((h1.comp (tendsto_sub_atTop_nat 1)).comp hψ).eventually_le_const hε
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 hv).eventually_lt_const hε
  have h2 := (tendsto_zero_iff_norm_tendsto_zero.1 hw).eventually_lt_const hε
  obtain ⟨j, ⟨⟨h3, h4⟩, h5⟩, h6⟩ := (((hψ.eventually_ge_atTop (m + 2)).and hl).and h1).and h2 |>.exists
  have h7 := norm_pl_le e (ψ j) (s j) (L j) (io e m v' - v)
  have h8 := norm_pl_le e (ψ j) (s j) (L j) (io e m w' - w)
  rw [map_sub] at h7 h8
  obtain ⟨c, c1, c2, c3⟩ := level_clus e h3 h4 (s j) (L j) hv3 hw1 (by
    have h9 : pl e (ψ j) (s j) (L j) (io e m v') - io e m v' =
        (pl e (ψ j) (s j) (L j) (io e m v') - pl e (ψ j) (s j) (L j) v) + (pl e (ψ j) (s j) (L j) v - v) -
          (io e m v' - v) := by abel
    rw [h9]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith) (by
    have h9 := norm_le_norm_add_norm_sub (pl e (ψ j) (s j) (L j) w) (pl e (ψ j) (s j) (L j) (io e m w'))
    rw [norm_sub_rev] at h9
    linarith)
  have h9 := norm_Pz_le e c (io e m v' - v)
  have h10 := norm_Pz_le e c (io e m w' - w)
  rw [map_sub] at h9 h10
  refine ⟨c, ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h11 : Pz e c v - v = (Pz e c (io e m v') - io e m v') - (Pz e c (io e m v') - Pz e c v) +
        (io e m v' - v) := by abel
    rw [h11]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
    linarith
  · have h11 := norm_le_norm_add_norm_sub (Pz e c (io e m w')) (Pz e c w)
    linarith
  · obtain ⟨t, ht⟩ := hz j
    exact (c3 z t).1 ht
  · obtain ⟨t, ht⟩ := hz j
    exact (c3 z t).2 ht

/-- **Lemma 6.3.** -/
theorem exists_clus [CompactSpace X] : ∃ c, Pz e c v = v ∧ Pz e c w = 0 ∧
    (∀ z, (∀ j, ∃ t, L j ≤ R.pt (ψ j) t z) → c ≤ z) ∧ ∀ z, (∀ j, ∃ t, R.pt (ψ j) t z ≤ L j) → z ≤ c := by
  choose c h1 h2 h3 h4 using fun i : ℕ => exists_clus_eps e hψ L s hv hw (Nat.one_div_pos_of_nat (α := ℝ) (n := i))
  obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map c) (by simp)
  have hc : Tendsto c (hyperfilter ℕ : Filter ℕ) (𝓝 x) := hx
  have hε : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) (hyperfilter ℕ : Filter ℕ) (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  have h8 : Tendsto (fun i : ℕ => 8 * (1 / ((i : ℝ) + 1))) (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
    have h9 := hε.const_mul 8
    rwa [mul_zero] at h9
  refine ⟨x, ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h9 := (((continuous_Pz e v).tendsto x).comp hc).sub_const v
    exact sub_eq_zero.1 (tendsto_nhds_unique h9 (squeeze_zero_norm h1 h8))
  · exact tendsto_nhds_unique (((continuous_Pz e w).tendsto x).comp hc) (squeeze_zero_norm h2 h8)
  · exact le_of_tendsto_below hχ.out hc tendsto_const_nhds hε (Eventually.of_forall fun i => h3 i z hz)
  · exact le_of_tendsto_below hχ.out tendsto_const_nhds hc hε (Eventually.of_forall fun i => h4 i z hz)

end Seq

/-! ### Intersections and sums -/

theorem tendsto_kap : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 6)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 6)

/-- For `v ∈ H_a` and even `n` the projection of `v` to `E_n` is almost in the lower space of `a_n⁺`. -/
theorem near_lower {n : ℕ} (hn : Even n) {a : X} {v : H} (hv : Pz e a v = v) {t : Shift}
    (ht : ∀ t', R.pt n t' a ≤ R.pt n t a) :
    ‖pj e n v - selProj (R.st n).lv.lev false (R.pt n t a) (pj e n v)‖ ≤ 8 * R.lam n * ‖v‖ := by
  have hs : sgn n = false := decide_eq_false (not_not.2 hn)
  obtain ⟨u, hu⟩ : ∃ u, u = pj e n v - selProj (R.st n).lv.lev false (R.pt n t a) (pj e n v) := ⟨_, rfl⟩
  rw [← hu]
  have h1 : ∀ g ∈ bl (R.st n).lv.lev (Sel false (R.pt n t a)), inner ℂ u g = 0 := fun g hg => by
    rw [hu]
    exact inner_sub_selProj _ hg
  have h2 : ‖Pz e a (io e n u)‖ ≤ 8 * R.lam n * ‖u‖ := Pz_outer e n a fun t' =>
    selProj_eq_zero _ fun g hg => h1 g (by
      rw [hs] at hg
      exact sel_mono _ _ (ht t') hg)
  have h3 : inner ℂ u u = inner ℂ (Pz e a (io e n u)) v := by
    have h4 : inner ℂ u u = inner ℂ u (pj e n v) := by
      nth_rw 2 [hu]
      rw [inner_sub_right, h1 _ (selProj_mem _ _ _), sub_zero]
    rw [h4, inner_pj, inner_Pz, hv]
  have h5 : ‖u‖ ^ 2 ≤ 8 * R.lam n * ‖u‖ * ‖v‖ := by
    have h6 : ‖(inner ℂ u u : ℂ)‖ = ‖u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]
      exact congrArg (· ^ 2) (Complex.norm_of_nonneg (norm_nonneg u))
    rw [← h6, h3]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
  have h0 := R.lam_pos n
  rcases (norm_nonneg u).eq_or_lt with h6 | h6
  · rw [← h6]
    positivity
  · refine le_of_mul_le_mul_right ?_ h6
    rw [sq] at h5
    linarith

/-- **Proposition 6.4**, intersections. -/
theorem mem_Hz_inf [CompactSpace X] {a b : X} {v : H} (ha : v ∈ Hz e a) (hb : v ∈ Hz e b) : v ∈ Hz e (a ⊓ b) := by
  choose ta hta using fun n => exists_shift_max hχ.out (R.st n).k (R.st n).N a
  choose tb htb using fun n => exists_shift_max hχ.out (R.st n).k (R.st n).N b
  have hψ : Tendsto (fun j : ℕ => 2 * j) atTop atTop := tendsto_atTop_mono (fun j => show j ≤ 2 * j by omega) tendsto_id
  obtain ⟨c, h1, -, h2, -⟩ := exists_clus e hψ (fun j => R.pt (2 * j) (ta _) a ⊓ R.pt (2 * j) (tb _) b)
    (fun _ => false) (v := v) (w := 0) (by
      have h3 : ∀ n, Even n → ‖pl e n false (R.pt n (ta n) a ⊓ R.pt n (tb n) b) v - v‖ ≤
          (1 / 2 : ℝ) ^ (n + 6) * (8 * ‖v‖) + ‖io e n (pj e n v) - v‖ := fun n hn => by
        refine (norm_sub_le_norm_sub_add_norm_sub _ (io e n (pj e n v)) _).trans (add_le_add ?_ le_rfl)
        rw [pl_apply, ← map_sub, (io e n).norm_map, norm_sub_rev]
        have h4 := R.lam_pos n
        refine (norm_sub_selProj_le_of (R.st n).lv.lev (c := 8 * R.lam n * ‖v‖) (by positivity) fun p hp => ?_).trans ?_
        · have h5 : ∀ {d : R.lat n}, ¬ Sel false d p →
              (R.st n).lv.lev.pr p (pj e n v) = (R.st n).lv.lev.pr p (pj e n v -
                selProj (R.st n).lv.lev false d (pj e n v)) := fun hd => by
            rw [map_sub, selProj_mem (R.st n).lv.lev _ _ p hd, sub_zero]
          by_cases hpa : p.1.1 ≤ R.pt n (ta n) a
          · have hpb : ¬ Sel false (R.pt n (tb n) b) p := fun hpb => hp (le_inf hpa hpb)
            rw [h5 hpb]
            exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
              (near_lower e hn hb (htb n)) (norm_nonneg _)))
          · rw [h5 (d := R.pt n (ta n) a) hpa]
            exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
              (near_lower e hn ha (hta n)) (norm_nonneg _)))
        · have h5 := mul_le_mul_of_nonneg_right (R.ok n).kap (show 0 ≤ 8 * ‖v‖ by positivity)
          refine le_trans (le_of_eq ?_) h5
          ring
      have h4 : Tendsto (fun n => (1 / 2 : ℝ) ^ (n + 6) * (8 * ‖v‖) + ‖io e n (pj e n v) - v‖) atTop (𝓝 0) := by
        have h5 := (tendsto_kap.mul_const (8 * ‖v‖)).add (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_io_pj e v))
        rwa [zero_mul, zero_add] at h5
      exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
        (fun j => h3 (2 * j) (even_two_mul j)) (h4.comp hψ))) (by
      simp only [map_zero]
      exact tendsto_const_nhds)
  exact Hz_mono e (le_inf (h2 a fun j => ⟨_, inf_le_left⟩) (h2 b fun j => ⟨_, inf_le_right⟩)) h1

/-- For `w` orthogonal to `H_a` and odd `n` the projection of `w` to `E_n` is almost orthogonal to the upper space of
`a_n⁻`. -/
theorem near_upper {n : ℕ} (hn : ¬ Even n) {a : X} {w : H} (hw : Pz e a w = 0) {g : (R.st n).lv.E}
    (hg : g ∈ bl (R.st n).lv.lev (Sel true (R.pt n zeroShift a))) :
    ‖inner ℂ g (pj e n w)‖ ≤ 8 * R.lam n * ‖w‖ * ‖g‖ := by
  have hs : sgn n = true := decide_eq_true hn
  have h1 : ‖Pz e a (io e n g) - io e n g‖ ≤ 8 * R.lam n * ‖g‖ := Pz_inner e n a fun t =>
    selProj_of_mem _ (by
      rw [hs]
      exact sel_mono _ _ (pt_mono hχ.out (show zeroShift ≤ t from t.2.1) le_rfl) hg)
  have h2 : inner ℂ g (pj e n w) = - inner ℂ (Pz e a (io e n g) - io e n g) w := by
    rw [inner_sub_left, inner_Pz, hw, inner_zero_right, inner_pj, zero_sub, neg_neg]
  rw [h2, norm_neg]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg w)).trans (le_of_eq ?_))
  ring

/-- **Proposition 6.4**, sums: a vector orthogonal to `H_a` and `H_b` is orthogonal to `H_{a ∨ b}`. -/
theorem Pz_sup [CompactSpace X] {a b : X} {w : H} (ha : Pz e a w = 0) (hb : Pz e b w = 0) : Pz e (a ⊔ b) w = 0 := by
  have hψ : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ 2 * j + 1 by omega) tendsto_id
  obtain ⟨c, -, h1, -, h2⟩ := exists_clus e hψ (fun j => R.pt (2 * j + 1) zeroShift a ⊔ R.pt (2 * j + 1) zeroShift b)
    (fun _ => true) (v := 0) (w := w) (by
      simp only [map_zero]
      exact tendsto_const_nhds) (by
      have h3 : ∀ n, ¬ Even n → ‖pl e n true (R.pt n zeroShift a ⊔ R.pt n zeroShift b) w‖ ≤
          (1 / 2 : ℝ) ^ (n + 6) * (8 * ‖w‖) := fun n hn => by
        rw [pl_apply, (io e n).norm_map]
        have h4 := R.lam_pos n
        refine (norm_selProj_le_of (R.st n).lv.lev (c := 8 * R.lam n * ‖w‖) (by positivity)
          fun p hp g hg => ?_).trans ?_
        · have h5 : ∀ {d : R.lat n}, Sel true d p → g ∈ bl (R.st n).lv.lev (Sel true d) := fun hd q hq => by
            rw [← hg]
            exact (R.st n).lv.lev.pr_ne (fun h => hq (by rw [h]; exact hd)) g
          by_cases hpa : R.pt n zeroShift a ≤ p.1.2
          · have hpb : Sel true (R.pt n zeroShift b) p := fun hpb => hp (sup_le hpa hpb)
            exact near_upper e hn hb (h5 hpb)
          · exact near_upper e hn ha (h5 hpa)
        · have h5 := mul_le_mul_of_nonneg_right (R.ok n).kap (show 0 ≤ 8 * ‖w‖ by positivity)
          refine le_trans (le_of_eq ?_) h5
          ring
      have h4 : Tendsto (fun n => (1 / 2 : ℝ) ^ (n + 6) * (8 * ‖w‖)) atTop (𝓝 0) := by
        have h5 := tendsto_kap.mul_const (8 * ‖w‖)
        rwa [zero_mul] at h5
      exact squeeze_zero_norm (fun j => h3 (2 * j + 1) (Nat.not_even_two_mul_add_one j)) (h4.comp hψ))
  have h3 : a ⊔ b ≤ c := sup_le (h2 a fun j => ⟨_, le_sup_left⟩) (h2 b fun j => ⟨_, le_sup_right⟩)
  exact Pz_eq_zero e fun x hx => inner_of_mem e (Hz_mono e h3 hx) h1

end Limits

end FinInv.CompLat
