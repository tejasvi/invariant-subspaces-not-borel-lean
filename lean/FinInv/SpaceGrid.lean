import FinInv.SpecSpaceScheme
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The refresh rounds

The notation is that of `FinInv/SpecSpaceScheme.lean`. This file contains the rounds as a construction on the simplex
`Δ` of the probability measures on `Fin k`, for a set `P ⊆ Δ` that contains the vertices.

* `exists_rat`: a probability measure on a finite set is close to one with rational values and no larger support.
* `tent`, `th M j x = ∏_w tent (M x_w - j_w)`: a partition of unity on `Δ`, indexed by the `j : Fin k → {0, …, M}`. At
  most `2^k` of these functions are positive at a point.
* `GS P`: a round: the symbols `L`, the measures `R x`, and the symbols `ver w` of the vertices. Every symbol is
  charged by `R x` for some `x ∈ P`.
* `Next`: the relations between two consecutive rounds. `exists_next`: let `M` be large, let the new symbols be the
  `j` with `th M j x > 0` for some `x ∈ P`, and let `b_j` be a rational approximation of the measure `R (j / |j|)`,
  restricted to the symbols `L` and divided by its mass. If `th M j x > 0`, then `j / |j|` is close to `x`.
* `exists_rounds`: a sequence of rounds.
-/

namespace FinInv.Space

open Classical Finset

/-! ### Measures on finite sets -/

section Prob

variable {S : Type} {L : Finset S} {μ : S → ℝ}

theorem IsProb.le_one (h : IsProb L μ) (v : S) : μ v ≤ 1 := by
  by_cases hv : v ∈ L
  · rw [← h.sum]
    exact single_le_sum (fun u _ => h.nonneg u) hv
  · rw [h.zero v hv]
    exact zero_le_one

theorem isProb_dir {a : S} (ha : a ∈ L) : IsProb L (dir a) where
  nonneg v := by
    unfold dir
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  zero v hv := by
    unfold dir
    exact ite_eq_right fun h : v = a => hv (h ▸ ha)
  sum := by
    unfold dir
    rw [sum_ite_eq' L a fun _ => (1 : ℝ), ite_eq_left ha]

theorem dir_self (a : S) : dir a a = 1 := ite_eq_left rfl

theorem dir_ne {a v : S} (h : v ≠ a) : dir a v = 0 := ite_eq_right h

/-- A measure that charges only one point. -/
theorem IsProb.eq_dir (h : IsProb L μ) {a : S} (ha : ∀ v, 0 < μ v → v = a) : μ = dir a := by
  have h1 : ∀ v, v ≠ a → μ v = 0 := fun v hv => le_antisymm (not_lt.1 fun h2 => hv (ha v h2)) (h.nonneg v)
  have h2 : a ∈ L := by
    by_contra h3
    have h4 := h.sum
    rw [sum_eq_zero fun v hv => h1 v fun h5 => h3 (h5 ▸ hv)] at h4
    exact zero_ne_one h4
  funext v
  by_cases hv : v = a
  · rw [hv, dir_self, ← h.sum, sum_eq_single a (fun u _ hu => h1 u hu) fun h3 => absurd h2 h3]
  · rw [h1 v hv, dir_ne hv]

/-- A measure with the value `1` at a point. -/
theorem IsProb.eq_dir_of_one (h : IsProb L μ) {a : S} (ha : a ∈ L) (h1 : μ a = 1) : μ = dir a := by
  refine h.eq_dir fun v hv => ?_
  by_contra h2
  have hvL : v ∈ L := by
    by_contra h3
    exact hv.ne' (h.zero v h3)
  have h3 : μ a + μ v ≤ ∑ u ∈ L, μ u := by
    rw [← sum_pair (Ne.symm h2)]
    exact sum_le_sum_of_subset_of_nonneg (insert_subset ha (singleton_subset_iff.2 hvL)) fun u _ _ => h.nonneg u
  rw [h.sum] at h3
  linarith

theorem ell1_nonneg (L : Finset S) (f : S → ℝ) : 0 ≤ ell1 L f := sum_nonneg fun _ _ => abs_nonneg _

theorem ell1_add_le (L : Finset S) (f g : S → ℝ) : ell1 L (fun v => f v + g v) ≤ ell1 L f + ell1 L g := by
  unfold ell1
  rw [← sum_add_distrib]
  exact sum_le_sum fun v _ => abs_add_le _ _

theorem ell1_tri (L : Finset S) (f g h : S → ℝ) :
    ell1 L (fun v => f v - h v) ≤ ell1 L (fun v => f v - g v) + ell1 L fun v => g v - h v := by
  refine le_trans (le_of_eq ?_) (ell1_add_le L _ _)
  unfold ell1
  exact sum_congr rfl fun v _ => by
    change |f v - h v| = |f v - g v + (g v - h v)|
    rw [sub_add_sub_cancel]

/-- A convex combination of measures that are close to `g`. -/
theorem ell1_mean_le {S' : Type} {L' : Finset S'} {c : S' → ℝ} (hc : IsProb L' c) (f : S' → S → ℝ) (g : S → ℝ) {δ : ℝ}
    (h : ∀ z ∈ L', 0 < c z → ell1 L (fun v => f z v - g v) ≤ δ) :
    ell1 L (fun v => ∑ z ∈ L', c z * f z v - g v) ≤ δ := by
  have h1 : ∀ v, ∑ z ∈ L', c z * f z v - g v = ∑ z ∈ L', c z * (f z v - g v) := fun v => by
    simp only [mul_sub, sum_sub_distrib]
    rw [← sum_mul, hc.sum, one_mul]
  unfold ell1
  calc ∑ v ∈ L, |∑ z ∈ L', c z * f z v - g v| ≤ ∑ v ∈ L, ∑ z ∈ L', c z * |f z v - g v| := sum_le_sum fun v _ => by
        rw [h1]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
        rw [abs_mul, abs_of_nonneg (hc.nonneg z)]
    _ = ∑ z ∈ L', c z * ell1 L (fun v => f z v - g v) := by
        rw [sum_comm]
        exact sum_congr rfl fun z _ => (mul_sum _ _ _).symm
    _ ≤ ∑ z ∈ L', c z * δ := sum_le_sum fun z hz => by
        rcases (hc.nonneg z).eq_or_lt with h2 | h2
        · rw [← h2, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (h z hz h2) h2.le
    _ = δ := by rw [← sum_mul, hc.sum, one_mul]

/-- **Rational approximation.** -/
theorem exists_rat (h : IsProb L μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : S → ℝ, IsProb L b ∧ IsRat b ∧ (∀ v, 0 < b v → 0 < μ v) ∧ ell1 L (fun v => b v - μ v) ≤ δ := by
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ L, 0 < μ a := by
    by_contra h1
    push Not at h1
    have h2 := h.sum
    have h3 := sum_nonpos h1
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (L.card : ℝ) / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  obtain ⟨f, hf⟩ : ∃ f : S → ℚ, f = fun v => (⌊N * μ v⌋₊ : ℚ) / N := ⟨_, rfl⟩
  have hf0 : ∀ v, (0 : ℝ) ≤ f v := fun v => by
    rw [hf]
    push_cast
    positivity
  have hf1 : ∀ v, (f v : ℝ) ≤ μ v := fun v => by
    rw [hf]
    push_cast
    rw [div_le_iff₀ hN0, mul_comm (μ v)]
    exact Nat.floor_le (mul_nonneg hN0.le (h.nonneg v))
  have hf2 : ∀ v, μ v - f v ≤ 1 / N := fun v => by
    have h1 := Nat.lt_floor_add_one ((N : ℝ) * μ v)
    rw [hf]
    push_cast
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN0]
    linarith
  obtain ⟨b, hb⟩ : ∃ b : S → ℝ, b = fun v =>
    if v = a then ((1 - ∑ u ∈ L.erase a, f u : ℚ) : ℝ) else (f v : ℝ) := ⟨_, rfl⟩
  have hsum : μ a + ∑ u ∈ L.erase a, μ u = 1 := by rw [add_sum_erase L μ ha, h.sum]
  have hba : b a = 1 - ∑ u ∈ L.erase a, (f u : ℝ) := by
    rw [hb]
    dsimp only
    rw [ite_eq_left rfl]
    push_cast
    rfl
  have hbv : ∀ v, v ≠ a → b v = f v := fun v hv => by
    rw [hb]
    exact ite_eq_right hv
  have h1 : μ a ≤ b a := by
    have h2 : ∑ u ∈ L.erase a, (f u : ℝ) ≤ ∑ u ∈ L.erase a, μ u := sum_le_sum fun u _ => hf1 u
    rw [hba]
    linarith
  have h2 : b a - μ a ≤ L.card / N := by
    have h3 : ∑ u ∈ L.erase a, (μ u - f u) ≤ ∑ u ∈ L.erase a, (1 / (N : ℝ)) := sum_le_sum fun u _ => hf2 u
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h3
    have h4 : ((L.erase a).card : ℝ) ≤ L.card := by exact_mod_cast card_le_card (erase_subset a L)
    have h5 : ((L.erase a).card : ℝ) * (1 / N) ≤ L.card / N := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right h4 hN0.le
    rw [hba]
    linarith
  refine ⟨b, ⟨fun v => ?_, fun v hv => ?_, ?_⟩, fun v => ?_, fun v hv => ?_, ?_⟩
  · by_cases hva : v = a
    · rw [hva]
      exact ha0.le.trans h1
    · rw [hbv v hva]
      exact hf0 v
  · have hva : v ≠ a := fun h3 => hv (h3 ▸ ha)
    rw [hbv v hva]
    exact le_antisymm ((hf1 v).trans (h.zero v hv).le) (hf0 v)
  · rw [← add_sum_erase L b ha, sum_congr rfl fun u hu => hbv u (ne_of_mem_erase hu), hba]
    ring
  · rw [hb]
    dsimp only
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · by_cases hva : v = a
    · rw [hva]
      exact ha0
    · rw [hbv v hva] at hv
      exact hv.trans_le (hf1 v)
  · unfold ell1
    rw [← add_sum_erase L _ ha]
    have h3 : ∑ u ∈ L.erase a, |b u - μ u| ≤ ∑ u ∈ L.erase a, (1 / (N : ℝ)) := sum_le_sum fun u hu => by
      rw [hbv u (ne_of_mem_erase hu), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hf1 u))]
      exact hf2 u
    rw [sum_const, nsmul_eq_mul, mul_one_div] at h3
    have h4 : ((L.erase a).card : ℝ) / N ≤ L.card / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (erase_subset a L)) hN0.le
    rw [abs_of_nonneg (sub_nonneg.2 h1)]
    have h5 : 2 * ((L.card : ℝ) / N) ≤ δ := by
      rw [div_lt_iff₀ hδ] at hN
      rw [← mul_div_assoc, div_le_iff₀ hN0]
      linarith
    linarith

/-- Uniform continuity of a family of measures on a compact set. -/
theorem exists_unif {Y : Type*} [PseudoMetricSpace Y] {K : Set Y} (hK : IsCompact K) (L : Finset S) {R : Y → S → ℝ}
    (hR : ∀ v, Continuous fun y => R y v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ K, ∀ y' ∈ K, dist y y' < r → ell1 L (fun v => R y v - R y' v) ≤ δ := by
  have h1 : ∀ v : S, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ K, ∀ y' ∈ K, dist y y' < r →
      |R y v - R y' v| ≤ δ / (L.card + 1) := fun v => by
    obtain ⟨r, hr, h2⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous (hR v).continuousOn)
      (δ / (L.card + 1)) (by positivity)
    exact ⟨r, hr, fun y hy y' hy' h3 => (h2 y hy y' hy' h3).le⟩
  choose r hr h2 using h1
  obtain ⟨ρ, hρ, h3⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ v ∈ L, ρ ≤ r v := by
    rcases L.eq_empty_or_nonempty with h4 | h4
    · exact ⟨1, one_pos, fun v hv => absurd (h4 ▸ hv) (notMem_empty v)⟩
    · exact ⟨L.inf' h4 r, (lt_inf'_iff h4).2 fun v _ => hr v, fun v hv => inf'_le r hv⟩
  refine ⟨ρ, hρ, fun y hy y' hy' h4 => ?_⟩
  unfold ell1
  refine (sum_le_sum fun v hv => h2 v y hy y' hy' (h4.trans_le (h3 v hv))).trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end Prob

/-! ### The partition of unity -/

/-- The tent function. -/
def tent (t : ℝ) : ℝ := max 0 (1 - |t|)

theorem tent_nonneg (t : ℝ) : 0 ≤ tent t := le_max_left _ _

theorem tent_pos {t : ℝ} : 0 < tent t ↔ |t| < 1 := by
  unfold tent
  rw [lt_max_iff]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · linarith
  · exact fun h => Or.inr (by linarith)

theorem tent_eq_zero {t : ℝ} (h : 1 ≤ |t|) : tent t = 0 := max_eq_left (by linarith)

theorem continuous_tent : Continuous tent := continuous_const.max (continuous_const.sub continuous_abs)

theorem sum_tent (M : ℕ) : ∀ t : ℝ, 0 ≤ t → t ≤ M → ∑ j ∈ range (M + 1), tent (t - j) = 1 := by
  induction M with
  | zero =>
    intro t h1 h2
    rw [Nat.cast_zero] at h2
    have h3 : t = 0 := le_antisymm h2 h1
    simp [h3, tent]
  | succ M ih =>
    intro t h1 h2
    push_cast at h2
    rw [sum_range_succ]
    rcases le_or_gt t M with h3 | h3
    · rw [ih t h1 h3, tent_eq_zero, add_zero]
      push_cast
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · rw [sum_range_succ, sum_eq_zero, zero_add]
      · unfold tent
        push_cast
        rw [abs_of_nonneg (show 0 ≤ t - M by linarith), abs_sub_comm,
          abs_of_nonneg (show 0 ≤ (M : ℝ) + 1 - t by linarith),
          max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · intro j hj
        have h4 : (j : ℝ) + 1 ≤ M := by exact_mod_cast mem_range.1 hj
        exact tent_eq_zero (le_trans (by linarith) (le_abs_self _))

variable {k : ℕ}

/-- The partition of unity. -/
def th (M : ℕ) (j : Fin k → ℕ) (x : Fin k → ℝ) : ℝ := ∏ w, tent (M * x w - j w)

theorem th_nonneg (M : ℕ) (j : Fin k → ℕ) (x : Fin k → ℝ) : 0 ≤ th M j x := prod_nonneg fun _ _ => tent_nonneg _

theorem th_pos {M : ℕ} {j : Fin k → ℕ} {x : Fin k → ℝ} (h : 0 < th M j x) (w : Fin k) : |M * x w - j w| < 1 := by
  refine tent_pos.1 (lt_of_le_of_ne (tent_nonneg _) fun h1 => h.ne' ?_)
  exact prod_eq_zero (mem_univ w) h1.symm

theorem continuous_th (M : ℕ) (j : Fin k → ℕ) : Continuous fun x : Fin k → ℝ => th M j x :=
  continuous_finsetProd _ fun w _ =>
    continuous_tent.comp ((continuous_const.mul (continuous_apply w)).sub continuous_const)

/-- The indices. -/
def grid (k M : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => range (M + 1)

theorem sum_th (M : ℕ) {x : Fin k → ℝ} (h0 : ∀ w, 0 ≤ x w) (h1 : ∀ w, x w ≤ 1) : ∑ j ∈ grid k M, th M j x = 1 := by
  unfold th grid
  rw [← prod_univ_sum (fun _ => range (M + 1)) fun w (j : ℕ) => tent (M * x w - j)]
  refine prod_eq_one fun w _ => sum_tent M _ (mul_nonneg (Nat.cast_nonneg M) (h0 w)) ?_
  exact mul_le_of_le_one_right (Nat.cast_nonneg M) (h1 w)

/-- At most `2^k` functions are positive at a point. -/
theorem card_th_le (M : ℕ) {x : Fin k → ℝ} (h0 : ∀ w, 0 ≤ x w) (L : Finset (Fin k → ℕ)) :
    (L.filter fun j => 0 < th M j x).card ≤ 2 ^ k := by
  have h1 : (L.filter fun j => 0 < th M j x) ⊆
      Fintype.piFinset fun w => ({⌊M * x w⌋₊, ⌊M * x w⌋₊ + 1} : Finset ℕ) := fun j hj => by
    refine Fintype.mem_piFinset.2 fun w => ?_
    have h2 := abs_lt.1 (th_pos (mem_filter.1 hj).2 w)
    have h3 : (0 : ℝ) ≤ M * x w := mul_nonneg (Nat.cast_nonneg M) (h0 w)
    have h4 := Nat.floor_le h3
    have h5 := Nat.lt_floor_add_one ((M : ℝ) * x w)
    have h6 : (⌊(M : ℝ) * x w⌋₊ : ℝ) < j w + 1 := by linarith
    have h7 : (j w : ℝ) < ⌊(M : ℝ) * x w⌋₊ + 1 + 1 := by linarith
    have h8 : ⌊(M : ℝ) * x w⌋₊ < j w + 1 := by exact_mod_cast h6
    have h9 : j w < ⌊(M : ℝ) * x w⌋₊ + 1 + 1 := by exact_mod_cast h7
    rw [mem_insert, mem_singleton]
    omega
  refine (card_le_card h1).trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_prod fun w _ => card_le_two).trans (le_of_eq ?_)
  rw [prod_const, card_univ, Fintype.card_fin]

variable (k) in
/-- The simplex of the probability measures on `Fin k`. -/
def Smp : Set (Fin k → ℝ) := {x | (∀ w, 0 ≤ x w) ∧ ∑ w, x w = 1}

variable (k) in
theorem isCompact_smp : IsCompact (Smp k) := by
  have h1 : IsClosed {x : Fin k → ℝ | ∀ w, 0 ≤ x w} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_le continuous_const (continuous_apply w)
  have h2 : IsClosed {x : Fin k → ℝ | ∑ w, x w = 1} :=
    isClosed_eq (continuous_finsetSum _ fun w _ => continuous_apply w) continuous_const
  refine (isCompact_univ_pi fun _ : Fin k => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (h1.inter h2)
    fun x hx w _ => ⟨hx.1 w, hx.2 ▸ single_le_sum (fun u _ => hx.1 u) (mem_univ w)⟩

/-- The point `j / |j|`. -/
noncomputable def nrm (j : Fin k → ℕ) : Fin k → ℝ := fun w => (j w : ℝ) / ∑ u, (j u : ℝ)

theorem nrm_near {M : ℕ} (hM : k < M) {j : Fin k → ℕ} {x : Fin k → ℝ} (hx : ∑ w, x w = 1) (h : 0 < th M j x) :
    nrm j ∈ Smp k ∧ dist (nrm j) x ≤ (k + 1) / M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le k) hM
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∑ u, (j u : ℝ) := ⟨_, rfl⟩
  have h1 : |(M : ℝ) - s| ≤ k := by
    have h2 : (M : ℝ) - s = ∑ w, (M * x w - j w) := by rw [sum_sub_distrib, ← mul_sum, hx, mul_one, hs]
    rw [h2]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ => (th_pos h w).le).trans (le_of_eq ?_))
    simp
  have hkM : (k : ℝ) < M := by exact_mod_cast hM
  have hs0 : 0 < s := by linarith [(abs_le.1 h1).2]
  have hjs : ∀ w, (j w : ℝ) ≤ s := fun w => by
    rw [hs]
    exact single_le_sum (f := fun u => (j u : ℝ)) (fun u _ => Nat.cast_nonneg _) (mem_univ w)
  refine ⟨⟨fun w => ?_, ?_⟩, (dist_pi_le_iff (by positivity)).2 fun w => ?_⟩
  · exact div_nonneg (Nat.cast_nonneg _) (sum_nonneg fun u _ => Nat.cast_nonneg _)
  · unfold nrm
    rw [← sum_div, ← hs, div_self hs0.ne']
  · unfold nrm
    rw [Real.dist_eq, ← hs]
    have h2 : (j w : ℝ) / s - x w = (j w / s * (M - s) - (M * x w - j w)) / M := by
      field_simp
      ring
    rw [h2, abs_div, abs_of_pos hM0]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ (th_pos h w).le)) hM0.le
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hs0.le)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hs0).2 (hjs w))).trans h1

/-! ### The rounds -/

/-- The conditions on the set of the points: it consists of probability measures and contains the vertices. -/
structure Pts (P : Set (Fin k → ℝ)) : Prop where
  sub : P ⊆ Smp k
  ver : ∀ w, dir w ∈ P

/-- A round. -/
structure GS (P : Set (Fin k → ℝ)) where
  /-- The symbols. -/
  L : Finset (Fin k → ℕ)
  /-- The measures. -/
  R : (Fin k → ℝ) → (Fin k → ℕ) → ℝ
  /-- The symbols of the vertices. -/
  ver : Fin k → Fin k → ℕ
  cont : ∀ j, Continuous fun x => R x j
  prob : ∀ x ∈ P, IsProb L (R x)
  nonneg : ∀ x ∈ Smp k, ∀ j, 0 ≤ R x j
  supp : ∀ x ∈ Smp k, ∀ j, 0 < R x j → ∀ w, 0 < j w → 0 < x w
  ver_mem : ∀ w, ver w ∈ L
  ver_inj : Function.Injective ver
  ver_supp : ∀ w u, 0 < ver w u → u = w
  R_ver : ∀ w, R (dir w) = dir (ver w)
  act : ∀ j ∈ L, ∃ x ∈ P, 0 < R x j

/-- Two consecutive rounds with the error `δ`. -/
structure Next {P : Set (Fin k → ℝ)} (g g' : GS P) (δ : ℝ) (b : (Fin k → ℕ) → (Fin k → ℕ) → ℝ) : Prop where
  prob : ∀ z ∈ g'.L, IsProb g.L (b z)
  rat : ∀ z ∈ g'.L, IsRat (b z)
  ver : ∀ w, b (g'.ver w) = dir (g.ver w)
  near : ∀ x ∈ P, ∀ z, 0 < g'.R x z → ell1 g.L (fun v => b z v - g.R x v) ≤ δ
  card : ∀ x ∈ P, (g'.L.filter fun z => 0 < g'.R x z).card ≤ 2 ^ k
  supp : ∀ z ∈ g'.L, ∀ v, 0 < b z v → ∀ w, 0 < v w → 0 < z w

/-- The restriction of a measure, divided by its mass. -/
theorem exists_restrict {S : Type} {L : Finset S} {μ₀ r : S → ℝ} {δ : ℝ} (hδ : δ ≤ 1 / 2) (hμ₀ : IsProb L μ₀)
    (hr : ∀ v, 0 ≤ r v) (h₀ : ell1 L (fun v => r v - μ₀ v) ≤ δ) : ∃ r' : S → ℝ, IsProb L r' ∧
      (∀ v, 0 < r' v → 0 < r v) ∧ ∀ μ, IsProb L μ → ell1 L (fun v => r v - μ v) ≤ δ →
        ell1 L (fun v => r' v - μ v) ≤ 2 * δ := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ v ∈ L, r v := ⟨_, rfl⟩
  have h1 : ∀ μ, IsProb L μ → ell1 L (fun v => r v - μ v) ≤ δ → |m - 1| ≤ δ := fun μ hμ h => by
    rw [hm, ← hμ.sum, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans h
  have hm0 : 0 < m := by linarith [(abs_le.1 (h1 μ₀ hμ₀ h₀)).1]
  refine ⟨fun v => if v ∈ L then r v / m else 0, ⟨fun v => ?_, fun v hv => ite_eq_right hv, ?_⟩, fun v hv => ?_,
    fun μ hμ h => ?_⟩
  · split_ifs
    · exact div_nonneg (hr v) hm0.le
    · exact le_rfl
  · rw [sum_congr rfl fun v hv => ite_eq_left hv, ← sum_div, ← hm, div_self hm0.ne']
  · have hv : 0 < (if v ∈ L then r v / m else 0) := hv
    by_cases hvL : v ∈ L
    · rw [ite_eq_left hvL] at hv
      exact (div_pos_iff_of_pos_right hm0).1 hv
    · rw [ite_eq_right hvL] at hv
      exact absurd hv (lt_irrefl _)
  · refine (ell1_tri L _ r _).trans ?_
    have h2 : ell1 L (fun v => (if v ∈ L then r v / m else 0) - r v) = |m - 1| := by
      unfold ell1
      have h3 : ∀ v ∈ L, |(if v ∈ L then r v / m else 0) - r v| = r v * (|m - 1| / m) := fun v hv => by
        rw [ite_eq_left hv]
        have h4 : r v / m - r v = r v * ((1 - m) / m) := by field_simp
        rw [h4, abs_mul, abs_of_nonneg (hr v), abs_div, abs_of_pos hm0, abs_sub_comm]
      rw [sum_congr rfl h3, ← sum_mul, ← hm]
      field_simp
    have h3 := h1 μ hμ h
    rw [h2]
    linarith

/-- **One round.** -/
theorem exists_next {P : Set (Fin k → ℝ)} (hP : Pts P) (g : GS P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g' : GS P) (b : (Fin k → ℕ) → (Fin k → ℕ) → ℝ), Next g g' δ b := by
  obtain ⟨δ', hδ', h1, h2⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 / 2 ∧ 3 * δ' ≤ δ :=
    ⟨min (1 / 2) (δ / 3), lt_min (by norm_num) (by linarith), min_le_left _ _,
      by linarith [min_le_right (1 / 2) (δ / 3)]⟩
  obtain ⟨r, hr, h3⟩ := exists_unif (isCompact_smp k) g.L g.cont hδ'
  obtain ⟨M, hM⟩ := exists_nat_gt (max (k : ℝ) ((k + 1) / r))
  have hkM : k < M := by exact_mod_cast (le_max_left _ _).trans_lt hM
  have hM0 : 0 < M := lt_of_le_of_lt (Nat.zero_le k) hkM
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hMr : ((k : ℝ) + 1) / M < r := by
    have h4 := (le_max_right (k : ℝ) _).trans_lt hM
    rw [div_lt_iff₀ hr] at h4
    rw [div_lt_iff₀ hM0']
    linarith
  obtain ⟨L', hL'⟩ : ∃ L' : Finset (Fin k → ℕ), L' = (grid k M).filter fun j => ∃ x ∈ P, 0 < th M j x := ⟨_, rfl⟩
  have hle : ∀ x ∈ Smp k, ∀ w, x w ≤ 1 := fun x hx w => by
    rw [← hx.2]
    exact single_le_sum (fun u _ => hx.1 u) (mem_univ w)
  -- the indices outside the grid do not occur
  have hgrid : ∀ x ∈ Smp k, ∀ j, 0 < th M j x → j ∈ grid k M := fun x hx j hj => by
    refine Fintype.mem_piFinset.2 fun w => mem_range.2 ?_
    have h4 := (abs_lt.1 (th_pos hj w)).1
    have h5 := mul_le_of_le_one_right hM0'.le (hle x hx w)
    have h6 : (j w : ℝ) < M + 1 := by linarith
    exact_mod_cast h6
  have hprob : ∀ x ∈ P, IsProb L' fun j => th M j x := fun x hx => by
    have h4 : ∀ j, j ∉ L' → th M j x = 0 := fun j hj => by
      refine le_antisymm (not_lt.1 fun h5 => hj ?_) (th_nonneg M j x)
      rw [hL']
      exact mem_filter.2 ⟨hgrid x (hP.sub hx) j h5, x, hx, h5⟩
    refine ⟨fun j => th_nonneg M j x, h4, ?_⟩
    rw [← sum_th M (hP.sub hx).1 (hle x (hP.sub hx))]
    exact sum_subset (by rw [hL']; exact filter_subset _ _) fun j _ hj => h4 j hj
  obtain ⟨vr, hvr⟩ : ∃ vr : Fin k → Fin k → ℕ, vr = fun w => Pi.single w M := ⟨_, rfl⟩
  have hvr1 : ∀ w, vr w w = M := fun w => by rw [hvr]; simp
  have hvr0 : ∀ w u, u ≠ w → vr w u = 0 := fun w u h => by rw [hvr]; simp [h]
  have hth1 : ∀ w, th M (vr w) (dir w) = 1 := fun w => by
    refine prod_eq_one fun u _ => ?_
    by_cases hu : u = w
    · rw [hu, hvr1, dir_self]
      simp [tent]
    · rw [hvr0 w u hu, dir_ne hu]
      simp [tent]
  have hvrL : ∀ w, vr w ∈ L' := fun w => by
    have h4 : 0 < th M (vr w) (dir w) := by rw [hth1]; exact one_pos
    rw [hL']
    exact mem_filter.2 ⟨hgrid _ (hP.sub (hP.ver w)) _ h4, _, hP.ver w, h4⟩
  let g' : GS P :=
    { L := L'
      R := fun x j => th M j x
      ver := vr
      cont := fun j => continuous_th M j
      prob := hprob
      nonneg := fun x _ j => th_nonneg M j x
      supp := fun x _ j hj w hw => by
        have h4 := (abs_lt.1 (th_pos hj w)).1
        have h5 : (1 : ℝ) ≤ j w := by exact_mod_cast hw
        by_contra h6
        have h7 := mul_nonpos_of_nonneg_of_nonpos hM0'.le (not_lt.1 h6)
        linarith
      ver_mem := hvrL
      ver_inj := fun w u h => by
        by_contra h4
        have h5 := congrFun h w
        rw [hvr1, hvr0 u w h4] at h5
        exact hM0.ne' h5
      ver_supp := fun w u h => by
        by_contra h4
        rw [hvr0 w u h4] at h
        exact lt_irrefl _ h
      R_ver := fun w => (hprob _ (hP.ver w)).eq_dir_of_one (hvrL w) (hth1 w)
      act := fun j hj => by
        rw [hL'] at hj
        exact (mem_filter.1 hj).2 }
  -- the measures
  have hb : ∀ z : Fin k → ℕ, ∃ b : (Fin k → ℕ) → ℝ, z ∈ L' → nrm z ∈ Smp k ∧ IsProb g.L b ∧ IsRat b ∧
      (∀ v, 0 < b v → 0 < g.R (nrm z) v) ∧ ∀ x ∈ P, 0 < th M z x → ell1 g.L (fun v => b v - g.R x v) ≤ δ := fun z => by
    by_cases hz : z ∈ L'
    swap
    · exact ⟨fun _ => 0, fun h => absurd h hz⟩
    have hz' := hz
    rw [hL'] at hz'
    obtain ⟨-, x₀, hx₀, h4⟩ := mem_filter.1 hz'
    have h5 : ∀ x ∈ P, 0 < th M z x → ell1 g.L (fun v => g.R (nrm z) v - g.R x v) ≤ δ' := fun x hx h6 => by
      obtain ⟨h7, h8⟩ := nrm_near hkM (hP.sub hx).2 h6
      exact h3 _ h7 _ (hP.sub hx) (h8.trans_lt hMr)
    have h6 := (nrm_near hkM (hP.sub hx₀).2 h4).1
    obtain ⟨r', hr1, hr2, hr3⟩ := exists_restrict h1 (g.prob x₀ hx₀) (g.nonneg _ h6) (h5 x₀ hx₀ h4)
    obtain ⟨b, hb1, hb2, hb3, hb4⟩ := exists_rat hr1 hδ'
    refine ⟨b, fun _ => ⟨h6, hb1, hb2, fun v hv => hr2 v (hb3 v hv), fun x hx h7 => ?_⟩⟩
    have h8 := hr3 _ (g.prob x hx) (h5 x hx h7)
    have h9 := ell1_tri g.L b r' (g.R x)
    linarith
  choose b hb1 using hb
  refine ⟨g', b, fun z hz => (hb1 z hz).2.1, fun z hz => (hb1 z hz).2.2.1, fun w => ?_, fun x hx z hz => ?_,
    fun x hx => card_th_le M (hP.sub hx).1 L', fun z hz v hv w hw => ?_⟩
  · obtain ⟨-, h4, -, h5, -⟩ := hb1 (vr w) (hvrL w)
    have h6 : nrm (vr w) = dir w := by
      have h7 : ∑ u, (vr w u : ℝ) = M := by
        rw [sum_eq_single w (fun u _ hu => by rw [hvr0 w u hu, Nat.cast_zero]) fun h => absurd (mem_univ w) h, hvr1]
      funext u
      unfold nrm
      rw [h7]
      by_cases hu : u = w
      · rw [hu, hvr1, dir_self, div_self hM0'.ne']
      · rw [hvr0 w u hu, dir_ne hu, Nat.cast_zero, zero_div]
    refine h4.eq_dir fun v hv => ?_
    have h7 := h5 v hv
    rw [h6, g.R_ver] at h7
    by_contra h8
    rw [dir_ne h8] at h7
    exact lt_irrefl _ h7
  · have h4 : z ∈ L' := by
      by_contra h5
      exact (show 0 < th M z x from hz).ne' ((hprob x hx).zero z h5)
    exact (hb1 z h4).2.2.2.2 x hx hz
  · obtain ⟨h4, -, -, h5, -⟩ := hb1 z hz
    have h6 := g.supp _ h4 v (h5 v hv) w hw
    by_contra h7
    have h8 : z w = 0 := Nat.eq_zero_of_not_pos h7
    unfold nrm at h6
    rw [h8, Nat.cast_zero, zero_div] at h6
    exact lt_irrefl _ h6

/-! ### Mixtures of Dirac measures -/

/-- The measure `∑_i c_i δ_{f i}`. -/
noncomputable def mx {S : Type} (c : Fin k → ℝ) (f : Fin k → S) : S → ℝ := fun v => ∑ i, c i * dir (f i) v

theorem mx_pos {S : Type} {c : Fin k → ℝ} (hc : ∀ i, 0 ≤ c i) {f : Fin k → S} {v : S} (h : 0 < mx c f v) :
    ∃ i, 0 < c i ∧ v = f i := by
  by_contra h1
  push Not at h1
  refine h.ne' (sum_eq_zero fun i _ => ?_)
  rcases (hc i).eq_or_lt with h2 | h2
  · rw [← h2, zero_mul]
  · rw [dir_ne (h1 i h2), mul_zero]

theorem isProb_mx {S : Type} {L : Finset S} {c : Fin k → ℝ} (hc : IsProb univ c) {f : Fin k → S} (hf : ∀ i, f i ∈ L) :
    IsProb L (mx c f) where
  nonneg v := sum_nonneg fun i _ => mul_nonneg (hc.nonneg i) ((isProb_dir (hf i)).nonneg v)
  zero v hv := sum_eq_zero fun i _ => by rw [(isProb_dir (hf i)).zero v hv, mul_zero]
  sum := by
    unfold mx
    rw [sum_comm, ← hc.sum]
    exact sum_congr rfl fun i _ => by rw [← mul_sum, (isProb_dir (hf i)).sum, mul_one]

theorem mx_dir {S : Type} (w : Fin k) (f : Fin k → S) : mx (dir w) f = dir (f w) := by
  funext v
  unfold mx
  rw [sum_eq_single w (fun i _ hi => by rw [dir_ne hi, zero_mul]) fun h => absurd (mem_univ w) h, dir_self, one_mul]

theorem mx_apply {S : Type} (c : Fin k → ℝ) {f : Fin k → S} (hf : Function.Injective f) (w : Fin k) :
    mx c f (f w) = c w := by
  unfold mx
  rw [sum_eq_single w (fun i _ hi => by rw [dir_ne fun h => hi (hf h).symm, mul_zero]) fun h => absurd (mem_univ w) h,
    dir_self, mul_one]

theorem isProb_of_mem {x : Fin k → ℝ} (hx : x ∈ Smp k) : IsProb univ x :=
  ⟨hx.1, fun v hv => absurd (mem_univ v) hv, hx.2⟩

/-- The symbol `e_w`. -/
def ev (w : Fin k) : Fin k → ℕ := Pi.single w 1

theorem ev_inj : Function.Injective (ev : Fin k → Fin k → ℕ) := fun w u h => by
  by_contra h1
  have h2 := congrFun h w
  unfold ev at h2
  rw [Pi.single_eq_same, Pi.single_eq_of_ne h1] at h2
  exact one_ne_zero h2

theorem ev_supp (w u : Fin k) (h : 0 < ev w u) : u = w := by
  by_contra h1
  unfold ev at h
  rw [Pi.single_eq_of_ne h1] at h
  exact lt_irrefl _ h

/-- The beginning. -/
noncomputable def gs0 {P : Set (Fin k → ℝ)} (hP : Pts P) : GS P where
  L := univ.image ev
  R x := mx x ev
  ver := ev
  cont j := continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  prob x hx := isProb_mx (isProb_of_mem (hP.sub hx)) fun i => mem_image_of_mem ev (mem_univ i)
  nonneg x hx j := 
    (isProb_mx (L := univ.image ev) (isProb_of_mem hx) fun i => mem_image_of_mem ev (mem_univ i)).nonneg j
  supp x hx j hj w hw := by
    obtain ⟨i, h1, rfl⟩ := mx_pos hx.1 hj
    rwa [ev_supp i w hw]
  ver_mem w := mem_image_of_mem ev (mem_univ w)
  ver_inj := ev_inj
  ver_supp := ev_supp
  R_ver w := mx_dir w ev
  act j hj := by
    obtain ⟨w, -, rfl⟩ := mem_image.1 hj
    refine ⟨_, hP.ver w, ?_⟩
    rw [mx_dir, dir_self]
    exact one_pos

/-- **The rounds.** -/
theorem exists_rounds {P : Set (Fin k → ℝ)} (hP : Pts P) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) :
    ∃ (g : ℕ → GS P) (b : ℕ → (Fin k → ℕ) → (Fin k → ℕ) → ℝ), g 0 = gs0 hP ∧
      ∀ n, Next (g n) (g (n + 1)) (δ n) (b n) := by
  choose f b h using fun (n : ℕ) (g : GS P) => exists_next hP g (hδ n)
  let G : ℕ → GS P := fun n => Nat.rec (gs0 hP) (fun n g => f n g) n
  exact ⟨G, fun n => b n (G n), rfl, fun n => h n (G n)⟩

end FinInv.Space
