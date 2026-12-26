import FinInv.SpacePhi

/-!
# In most copies a point is charged by one symbol

Let `m` be fixed. The space `E_{m+d}` of the tower in `FinInv/SpaceRun.lean` contains many copies of `E_m`. A copy is
a sequence `c` of `d` indices, and it has a map `φ_c : L_{m+d} → L_m`, the composition of the maps of the steps. For a
point `x ∈ Z` the measure `ν_{m+d}(x)` charges several symbols `s` in general. This file proves: if `d` is large, then
for most copies `c` the value `φ_c(s)` is the same for almost all `s` with respect to `ν_{m+d}(x)`.

This statement concerns only the scheme and the random maps. It is Lemma 5.2 of T. S. Tomar, "Operators with a
prescribed space of invariant subspaces", with its consequence for the single copies.

* `Cps Y m d`, `cmap Y m d c`: the copies and their maps. `cm` is `cmap` for the lattices of a scheme.
* `pr sc mp m d u u'`: the probability of `φ_c(u) = φ_c(u')`. `pr_succ`: for `z ≠ z'` the values `φ_α(z)` and `φ_α(z')`
  are independent with the laws `b_z` and `b_z'`, so the next probability is `∑ b_z(v) b_z'(v') pr v v'`.
* `qq`: the number `Q_d = ∑ ν(x)(s) ν(x)(s') pr s s'`, with `ν = ν_{m+d}`. By `t1`, `Q_{d+1} ≥ Q_d - 2η` always. In the
  steps of `t2`, `1 - Q_{d+1} ≤ (1 - θ)(1 - Q_d) + 2η`. So `Q_d → 1` (`tendsto_qq`).
* `mass c a`: the measure of `{s : φ_c(s) = a}`. `eventually_good`: for `δ, ε > 0` and all large `d` the number of the
  copies `c` without an element `a` of `L_m` with `mass c a ≥ 1 - δ` is at most `ε` times the number of all copies.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Space

open Filter Topology FinInv.CompLat Classical Finset

universe u

section Copies

variable (Y : Sys) (m : ℕ)

/-- The copies of the level `m` in the level `m + d`. -/
def Cps : ℕ → Type
  | 0 => Unit
  | d + 1 => (Bool × Y.A (m + d)) × Cps d

noncomputable instance instFintypeCps : ∀ d, Fintype (Cps Y m d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 => by
    have := instFintypeCps d
    exact inferInstanceAs (Fintype ((Bool × Y.A (m + d)) × Cps Y m d))

instance instNonemptyCps : ∀ d, Nonempty (Cps Y m d)
  | 0 => inferInstanceAs (Nonempty Unit)
  | d + 1 => by
    have := instNonemptyCps d
    exact inferInstanceAs (Nonempty ((Bool × Y.A (m + d)) × Cps Y m d))

/-- The map of a copy. -/
def cmap : ∀ d, Cps Y m d → KX (Y.V (m + d)) → KX (Y.V m)
  | 0, _, s => s
  | d + 1, c, s => cmap d c.2 (Y.φ (m + d) c.1.2 s)

theorem card_cps_pos (d : ℕ) : (0 : ℝ) < Fintype.card (Cps Y m d) := by exact_mod_cast Fintype.card_pos

theorem sum_cps (d : ℕ) (f : Cps Y m (d + 1) → ℝ) :
    ∑ c, f c = ∑ i : Bool × Y.A (m + d), ∑ c : Cps Y m d, f (i, c) :=
  Fintype.sum_prod_type (f : (Bool × Y.A (m + d)) × Cps Y m d → ℝ)

theorem card_cps (d : ℕ) : (Fintype.card (Cps Y m (d + 1)) : ℝ) =
    2 * Fintype.card (Y.A (m + d)) * Fintype.card (Cps Y m d) := by
  have h1 := sum_cps Y m d fun _ => 1
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_bool] at h1
  rw [h1]
  push_cast
  ring

end Copies

/-! ### The probabilities -/

section Law

variable {X : Type u} [TopologicalSpace X] {Z : Set X} {o ω : X} (sc : Scheme X Z o ω) (mp : ∀ n, Maps (sc.b n))
  (m : ℕ)

/-- The map of a copy, for a scheme. -/
def cm (d : ℕ) (c : Cps (sysOf sc mp) m d) : KX (sc.V (m + d)) → KX (sc.V m) := cmap (sysOf sc mp) m d c

/-- The probability of `φ_c(u) = φ_c(u')`. -/
noncomputable def pr (d : ℕ) (u u' : KX (sc.V (m + d))) : ℝ :=
  (Fintype.card (Cps (sysOf sc mp) m d) : ℝ)⁻¹ *
    ∑ c, if cm sc mp m d c u = cm sc mp m d c u' then (1 : ℝ) else 0

theorem pr_nonneg (d : ℕ) (u u' : KX (sc.V (m + d))) : 0 ≤ pr sc mp m d u u' :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => by split_ifs <;> norm_num)

theorem pr_self (d : ℕ) (u : KX (sc.V (m + d))) : pr sc mp m d u u = 1 := by
  unfold pr
  simp only [ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (card_cps_pos (sysOf sc mp) m d).ne'

theorem pr_le (d : ℕ) (u u' : KX (sc.V (m + d))) : pr sc mp m d u u' ≤ 1 := by
  rw [← pr_self sc mp m d u]
  unfold pr
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => ?_) (inv_nonneg.2 (Nat.cast_nonneg _))
  simp only [ite_true]
  split_ifs <;> norm_num

/-- The mean over the last step. -/
theorem pr_mean (d : ℕ) (z z' : KX (sc.V (m + d + 1))) : pr sc mp m (d + 1) z z' =
    (Fintype.card (mp (m + d)).A : ℝ)⁻¹ * ∑ α, pr sc mp m d ((mp (m + d)).φ α z) ((mp (m + d)).φ α z') := by
  have h0 := (mp (m + d)).card_pos.ne'
  have h1 := (card_cps_pos (sysOf sc mp) m d).ne'
  unfold pr
  rw [card_cps, sum_cps, Fintype.sum_prod_type, Fintype.sum_bool, ← mul_sum]
  change (2 * (Fintype.card (mp (m + d)).A : ℝ) * _)⁻¹ *
    (∑ α : (mp (m + d)).A, ∑ c, (if cm sc mp m d c ((mp (m + d)).φ α z) =
        cm sc mp m d c ((mp (m + d)).φ α z') then (1 : ℝ) else 0) +
      ∑ α : (mp (m + d)).A, ∑ c, (if cm sc mp m d c ((mp (m + d)).φ α z) =
        cm sc mp m d c ((mp (m + d)).φ α z') then (1 : ℝ) else 0)) = _
  field_simp
  ring

/-- The bilinear form. -/
noncomputable def kf (d : ℕ) (f g : KX (sc.V (m + d)) → ℝ) : ℝ := ∑ v, ∑ v', f v * g v' * pr sc mp m d v v'

/-- **Independence.** -/
theorem pr_succ (d : ℕ) {z z' : KX (sc.V (m + d + 1))} (hz : z ≠ z') :
    pr sc mp m (d + 1) z z' = kf sc mp m d (sc.b (m + d) z) (sc.b (m + d) z') := by
  rw [pr_mean]
  have h1 := (mp (m + d)).mean2 hz fun v v' => ((pr sc mp m d v v' : ℝ) : ℂ)
  unfold kf
  exact_mod_cast h1

theorem abs_kf_le (d : ℕ) (f g : KX (sc.V (m + d)) → ℝ) : |kf sc mp m d f g| ≤ ell1 univ f * ell1 univ g := by
  unfold kf ell1
  rw [sum_mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun v' _ => ?_))
  rw [abs_mul, abs_mul, abs_of_nonneg (pr_nonneg sc mp m d v v')]
  exact mul_le_of_le_one_right (by positivity) (pr_le sc mp m d v v')

theorem ell1_prob {S : Type} [Fintype S] {μ : S → ℝ} (h : IsProb univ μ) : ell1 univ μ = 1 := by
  unfold ell1
  rw [← h.sum]
  exact sum_congr rfl fun v _ => abs_of_nonneg (h.nonneg v)

/-- The form depends continuously on the measures. -/
theorem kf_near (d : ℕ) {μ μ' ν : KX (sc.V (m + d)) → ℝ} (h' : IsProb univ μ') (hν : IsProb univ ν) {η : ℝ}
    (h1 : ell1 univ (fun v => μ v - ν v) ≤ η) (h2 : ell1 univ (fun v => μ' v - ν v) ≤ η) :
    kf sc mp m d ν ν - 2 * η ≤ kf sc mp m d μ μ' := by
  have e : kf sc mp m d μ μ' - kf sc mp m d ν ν =
      kf sc mp m d (fun v => μ v - ν v) μ' + kf sc mp m d ν fun v => μ' v - ν v := by
    unfold kf
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v' _ => by ring
  have h3 := (neg_le_abs _).trans (abs_kf_le sc mp m d (fun v => μ v - ν v) μ')
  have h4 := (neg_le_abs _).trans (abs_kf_le sc mp m d ν fun v => μ' v - ν v)
  rw [ell1_prob h', mul_one] at h3
  rw [ell1_prob hν, one_mul] at h4
  linarith

theorem kf_le (d : ℕ) {μ : KX (sc.V (m + d)) → ℝ} (h : IsProb univ μ) : kf sc mp m d μ μ ≤ 1 := by
  have h1 := (le_abs_self _).trans (abs_kf_le sc mp m d μ μ)
  rwa [ell1_prob h, one_mul] at h1

/-! ### The recursion -/

variable (x : X)

/-- The number `Q_d`. -/
noncomputable def qq (d : ℕ) : ℝ := kf sc mp m d (sc.ν (m + d) x) (sc.ν (m + d) x)

theorem qq_le (d : ℕ) : qq sc mp m x d ≤ 1 := kf_le sc mp m d (sc.ν_prob (m + d) x)

theorem isProb_push (n : ℕ) : IsProb univ fun v => ∑ z, sc.ν (n + 1) x z * sc.b n z v where
  nonneg v := sum_nonneg fun z _ => mul_nonneg ((sc.ν_prob _ x).nonneg z) ((sc.b_prob n z).nonneg v)
  zero v h := absurd (mem_univ v) h
  sum := by
    rw [sum_comm, ← (sc.ν_prob (n + 1) x).sum]
    exact sum_congr rfl fun z _ => by rw [← mul_sum, (sc.b_prob n z).sum, mul_one]

/-- **Every step.** -/
theorem qq_step (d : ℕ) : qq sc mp m x d - 2 * sc.η (m + d) ≤ qq sc mp m x (d + 1) := by
  have hp := isProb_push sc x (m + d)
  refine (kf_near sc mp m d hp (sc.ν_prob (m + d) x) (sc.t1 (m + d) x) (sc.t1 (m + d) x)).trans ?_
  have h1 : kf sc mp m d (fun v => ∑ z, sc.ν (m + d + 1) x z * sc.b (m + d) z v)
      (fun v => ∑ z, sc.ν (m + d + 1) x z * sc.b (m + d) z v) =
      ∑ z, ∑ z', sc.ν (m + d + 1) x z * sc.ν (m + d + 1) x z' *
        kf sc mp m d (sc.b (m + d) z) (sc.b (m + d) z') := by
    refine Eq.trans ?_ sum_comm
    unfold kf
    simp only [sum_mul, mul_sum]
    rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_congr rfl fun v _ => sum_comm, sum_comm]
    refine sum_congr rfl fun z' _ => sum_congr rfl fun v _ => sum_congr rfl fun v' _ => by ring
  rw [h1]
  refine sum_le_sum fun z _ => sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg ((sc.ν_prob _ x).nonneg z) ((sc.ν_prob _ x).nonneg z'))
  by_cases hz : z = z'
  · rw [hz, pr_self]
    exact kf_le sc mp m d (sc.b_prob _ z')
  · exact (pr_succ sc mp m d hz).ge

/-- **The steps of `t2`.** -/
theorem qq_step' (d : ℕ) (h : ∀ z, 0 < sc.ν (m + d + 1) x z →
      ell1 univ (fun v => sc.b (m + d) z v - sc.ν (m + d) x v) ≤ sc.η (m + d)) :
    1 - qq sc mp m x (d + 1) ≤
      (1 - ∑ z, sc.ν (m + d + 1) x z ^ 2) * (1 - (qq sc mp m x d - 2 * sc.η (m + d))) := by
  obtain ⟨q, hq⟩ : ∃ q, q = qq sc mp m x d - 2 * sc.η (m + d) := ⟨_, rfl⟩
  have hν := sc.ν_prob (m + d + 1) x
  have h1 : ∑ z, ∑ z', sc.ν (m + d + 1) x z * sc.ν (m + d + 1) x z' * (if z = z' then (1 : ℝ) else q) ≤
      qq sc mp m x (d + 1) := by
    refine sum_le_sum fun z _ => sum_le_sum fun z' _ => ?_
    rcases (hν.nonneg z).eq_or_lt with h0 | h0
    · change _ ≤ sc.ν (m + d + 1) x z * sc.ν (m + d + 1) x z' * _
      rw [← h0, zero_mul, zero_mul, zero_mul]
    rcases (hν.nonneg z').eq_or_lt with h0' | h0'
    · change _ ≤ sc.ν (m + d + 1) x z * sc.ν (m + d + 1) x z' * _
      rw [← h0', mul_zero, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h0.le h0'.le)
    split_ifs with hz
    · rw [hz, pr_self]
    · rw [pr_succ sc mp m d hz, hq]
      exact kf_near sc mp m d (sc.b_prob _ z') (sc.ν_prob (m + d) x) (h z h0) (h z' h0')
  have h2 : ∑ z, ∑ z', sc.ν (m + d + 1) x z * sc.ν (m + d + 1) x z' * (if z = z' then (1 : ℝ) else q) =
      q + (1 - q) * ∑ z, sc.ν (m + d + 1) x z ^ 2 := by
    have h3 : ∀ z, ∑ z', sc.ν (m + d + 1) x z * sc.ν (m + d + 1) x z' * (if z = z' then (1 : ℝ) else q) =
        q * sc.ν (m + d + 1) x z + (1 - q) * sc.ν (m + d + 1) x z ^ 2 := fun z => by
      have h4 : ∀ z', sc.ν (m + d + 1) x z * sc.ν (m + d + 1) x z' * (if z = z' then (1 : ℝ) else q) =
          q * sc.ν (m + d + 1) x z * sc.ν (m + d + 1) x z' +
            if z = z' then (1 - q) * sc.ν (m + d + 1) x z ^ 2 else 0 := fun z' => by
        split_ifs with hz
        · rw [← hz]
          ring
        · ring
      rw [sum_congr rfl fun z' _ => h4 z', sum_add_distrib, ← mul_sum, hν.sum, mul_one, sum_ite_eq,
        ite_eq_left (mem_univ z)]
    rw [sum_congr rfl fun z _ => h3 z, sum_add_distrib, ← mul_sum, ← mul_sum, hν.sum, mul_one]
  rw [h2] at h1
  rw [← hq]
  linarith

/-- **The numbers `Q_d` tend to `1`.** -/
theorem tendsto_qq (hx : x ∈ Z) : Tendsto (fun d => 1 - qq sc mp m x d) atTop (𝓝 0) := by
  obtain ⟨N, h1, θ, h2, h3, h4, h5⟩ := sc.t2 x hx
  have hsq : ∀ n, ∑ z, sc.ν (n + 1) x z ^ 2 ≤ 1 := fun n => by
    have ht := sc.ν_prob (n + 1) x
    rw [← ht.sum]
    refine sum_le_sum fun z _ => ?_
    have h6 : sc.ν (n + 1) x z ≤ 1 := by
      rw [← ht.sum]
      exact single_le_sum (fun v _ => ht.nonneg v) (mem_univ z)
    rw [sq]
    exact mul_le_of_le_one_left (ht.nonneg z) h6
  have hθ1 : ∀ n, θ n ≤ 1 := fun n => by
    by_cases hn : N n
    · exact (h4 n hn).trans (hsq n)
    · rw [h3 n hn]
      exact zero_le_one
  refine tendsto_zero_of_rec (θ := fun d => θ (m + d)) (c := fun d => 2 * sc.η (m + d)) (m := 0)
    (fun d => sub_nonneg.2 (qq_le sc mp m x d)) (fun d => h2 _) (fun d => hθ1 _)
    (fun d => mul_nonneg zero_le_two (sc.η_nonneg _)) ?_ (fun d _ => ?_) ?_
  · exact (sc.η_sum.comp_injective (add_right_injective m)).mul_left 2
  · have h0 := sc.η_nonneg (m + d)
    have hv := qq_le sc mp m x d
    by_cases hn : N (m + d)
    · refine (qq_step' sc mp m x d (h1 _ hn)).trans ?_
      have h6 := h4 _ hn
      have h7 := h2 (m + d)
      calc _ ≤ (1 - θ (m + d)) * (1 - (qq sc mp m x d - 2 * sc.η (m + d))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ ≤ _ := by nlinarith
    · have h6 := qq_step sc mp m x d
      rw [h3 _ hn]
      linarith
  · have h6 := (tendsto_add_atTop_iff_nat m).2 h5
    have h7 : ∀ M, ∑ n ∈ range (M + m), θ n = ∑ n ∈ range m, θ n + ∑ d ∈ range M, θ (m + d) := fun M => by
      rw [add_comm, sum_range_add]
    have h8 := h6.congr h7
    have h9 := tendsto_atTop_add_const_left atTop (-∑ n ∈ range m, θ n) h8
    exact h9.congr fun M => neg_add_cancel_left _ _

/-! ### The copies -/

/-- The measure of the symbols that a copy maps to `a`. -/
noncomputable def mass (d : ℕ) (c : Cps (sysOf sc mp) m d) (a : KX (sc.V m)) : ℝ :=
  ∑ s, if cm sc mp m d c s = a then sc.ν (m + d) x s else 0

theorem mass_nonneg (d : ℕ) (c : Cps (sysOf sc mp) m d) (a : KX (sc.V m)) : 0 ≤ mass sc mp m x d c a :=
  sum_nonneg fun s _ => by
    split_ifs
    exacts [(sc.ν_prob _ x).nonneg s, le_rfl]

theorem sum_mass (d : ℕ) (c : Cps (sysOf sc mp) m d) : ∑ a, mass sc mp m x d c a = 1 := by
  unfold mass
  rw [sum_comm, ← (sc.ν_prob (m + d) x).sum]
  exact sum_congr rfl fun s _ => by rw [sum_ite_eq, ite_eq_left (mem_univ _)]

/-- `Q_d` is the mean of the sums of the squares. -/
theorem qq_eq (d : ℕ) : (Fintype.card (Cps (sysOf sc mp) m d) : ℝ) * qq sc mp m x d =
    ∑ c, ∑ a, mass sc mp m x d c a ^ 2 := by
  have h0 := (card_cps_pos (sysOf sc mp) m d).ne'
  have h1 : ∀ c, ∑ a, mass sc mp m x d c a ^ 2 = ∑ s, ∑ s', sc.ν (m + d) x s * sc.ν (m + d) x s' *
      if cm sc mp m d c s = cm sc mp m d c s' then (1 : ℝ) else 0 := fun c => by
    unfold mass
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun s' _ => ?_
    rw [sum_eq_single (cm sc mp m d c s) (fun a _ ha => by rw [ite_eq_right ha.symm, zero_mul])
      fun h => absurd (mem_univ _) h, ite_eq_left rfl]
    by_cases h : cm sc mp m d c s = cm sc mp m d c s'
    · rw [ite_eq_left h, ite_eq_left h.symm, mul_one]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]
  rw [sum_congr rfl fun c _ => h1 c, sum_comm]
  unfold qq kf pr
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun s' _ => ?_
  rw [← mul_sum]
  field_simp

/-- A copy is good if one symbol has almost the whole mass. -/
def Good (δ : ℝ) (d : ℕ) (c : Cps (sysOf sc mp) m d) : Prop := ∃ a, 1 - δ ≤ mass sc mp m x d c a

/-- **Most copies are good.** -/
theorem eventually_good (hx : x ∈ Z) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∀ᶠ d in atTop,
    ∑ c, (if Good sc mp m x δ d c then (0 : ℝ) else 1) ≤ ε * Fintype.card (Cps (sysOf sc mp) m d) := by
  filter_upwards [(tendsto_qq sc mp m x hx).eventually_le_const (mul_pos hδ hε)] with d hd
  have hc := card_cps_pos (sysOf sc mp) m d
  have h1 : ∀ c, δ * (if Good sc mp m x δ d c then (0 : ℝ) else 1) ≤ 1 - ∑ a, mass sc mp m x d c a ^ 2 := fun c => by
    split_ifs with h
    · rw [mul_zero, sub_nonneg, ← sum_mass sc mp m x d c]
      refine sum_le_sum fun a _ => ?_
      have h2 : mass sc mp m x d c a ≤ 1 := by
        rw [← sum_mass sc mp m x d c]
        exact single_le_sum (fun a _ => mass_nonneg sc mp m x d c a) (mem_univ a)
      rw [sq]
      exact mul_le_of_le_one_left (mass_nonneg sc mp m x d c a) h2
    · unfold Good at h
      push Not at h
      have h2 : ∑ a, mass sc mp m x d c a ^ 2 ≤ ∑ a, (1 - δ) * mass sc mp m x d c a := sum_le_sum fun a _ => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (h a).le (mass_nonneg sc mp m x d c a)
      rw [← mul_sum, sum_mass] at h2
      linarith
  have h2 := sum_le_sum fun c (_ : c ∈ univ) => h1 c
  rw [← mul_sum, sum_sub_distrib, ← qq_eq, sum_const, card_univ, nsmul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left hd hc.le
  refine le_of_mul_le_mul_left (h2.trans ?_) hδ
  linarith

end Law

end FinInv.Space
