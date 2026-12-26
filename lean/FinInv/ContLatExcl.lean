import FinInv.ContLatLattice
import FinInv.OpC

/-!
# There are no other invariant subspaces

The notation is that of `FinInv/ContLatSpaces.lean` and `FinInv/ContLatLattice.lean`.

* `Emb.no_pair`: let `⟨q(T) v, w⟩ = 0` for all polynomials `q`. Then for every `r > 0` it is not possible that at
  arbitrarily late test steps all pairs `(z, z')` with `‖z - v‖ < 4 r` and `‖z' - w‖ < 4 r` are linked. The
  proof is that of `FinInv.Base0.Emb.no_pair` (`FinInv/Base0H.lean`): a test step gives a lower bound
  `ϖ ≤ Re ⟨U x, y⟩` near `(v, w)`, which passes to all later levels by averaging over two copies, and in the limit to
  polynomials in `T`.
* `linked_of_late`: let `a ≪ least v`, where `a` is the label of a block, and let `g` be a vector of this block that is
  not orthogonal to `w`. At arbitrarily late test steps all pairs near `(v, w)` are linked, that is, `z` has a nonzero
  component in a block to which `z'` is not orthogonal. If `J` is the set of the blocks in which `z` has a component,
  then `a ≤ sup {lab j : j ∈ J}` by `late`, and by the graph steps of the cycle `g` is close to a sum of vectors of the
  blocks `j ∈ J`; one of them is not orthogonal to `z'`.
* `lat_eq`: every closed invariant subspace `N` is `HF f₀`, where `f₀` is the supremum of all `f` with `HF f ≤ N`.

These are Lemma 4.1 and Proposition 7.1 of T. S. Tomar, "Continuous lattices of invariant subspaces", version 2; the
paper credits the main steps of the proof to H. Liu and Q. Guo.
-/

set_option linter.unusedSectionVars false

namespace FinInv.ContLat

open Polynomial Filter Topology FinInv.Base0 FinInv.Q81 ISP ISP.Base41

universe u

variable {L : Type u} [CompleteLattice L] {Sig : Set ℂ}

section Pairs

variable {𝒯 : Tow Sig L} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emb 𝒯 H)

/-- The energy inequality for the distance to a vector of `E_m`. -/
theorem Emb.energy_sub (m : ℕ) (x : (𝒯.lev (m + 1)).lv.E) (a : (𝒯.lev m).lv.E) :
    ‖e.ι m (lm (𝒯.K m).V x) - e.ι m a‖ ^ 2 + ‖e.ι m (lp' (𝒯.K m).V x) - e.ι m a‖ ^ 2 ≤
      2 * ‖e.ι (m + 1) x - e.ι m a‖ ^ 2 := by
  have h1 := energy (𝒯.K m).V (x - 𝒯.J m a)
  have h2 : lm (𝒯.K m).V (𝒯.J m a) = a := lm_jmp _ a
  have h3 : lp' (𝒯.K m).V (𝒯.J m a) = a := lp'_jmp _ a
  rw [map_sub, map_sub, h2, h3] at h1
  rw [← map_sub, ← map_sub, ← e.ι_J m a, ← map_sub, (e.ι _).norm_map, (e.ι _).norm_map, (e.ι _).norm_map]
  exact h1

/-- The estimate at the level `m`. -/
def Emb.Est (v₀ w₀ : H) (ϖ k lam₁ : ℝ) (m : ℕ) (x y : (𝒯.lev m).lv.E)
    (U : (𝒯.lev m).lv.E →L[ℂ] (𝒯.lev m).lv.E) : Prop :=
  ϖ ≤ (inner ℂ y (U x)).re + k * (‖e.ι m x - v₀‖ ^ 2 + ‖e.ι m y - w₀‖ ^ 2) +
    (lam₁ - 𝒯.lam m) * (‖x‖ ^ 2 + ‖y‖ ^ 2)

theorem Emb.step_two {ϖ k lam₁ : ℝ} (hk : 0 ≤ k) {m : ℕ} (hlam : 𝒯.lam m ≤ lam₁) (a b : (𝒯.lev m).lv.E)
    (h : ∀ x y : (𝒯.lev m).lv.E, ∃ U ∈ (𝒯.lev m).W,
      e.Est (e.ι m a) (e.ι m b) ϖ k lam₁ m x y U) (x y : (𝒯.lev (m + 1)).lv.E) :
    ∃ U ∈ (𝒯.lev (m + 1)).W, e.Est (e.ι m a) (e.ι m b) ϖ k lam₁ (m + 1) x y U ∧
      ∃ q : ℂ[X], ‖e.hat (m + 1) U - aeval e.T q‖ ≤ 2 / ((m : ℝ) + 2) := by
  set V := (𝒯.K m).V with hV
  obtain ⟨U₁, hU₁, h1⟩ := h (lm V x) (lm V y)
  obtain ⟨U₂, hU₂, h2⟩ := h (lp' V x) (lp' V y)
  obtain ⟨C, hC, hCl, hlift⟩ := (𝒯.step m).lift
  obtain ⟨q, q1, q2, qS, q3, q4⟩ := hlift U₁ hU₁ U₂ hU₂
  have hB : 0 < (𝒯.lev (m + 1)).B := Fintype.card_pos
  have hq0 : q.coeff 0 = 0 := X_pow_dvd_iff.1 q1 0 hB
  have hcert : C * 𝒯.lam (m + 1) + 1 / ((m : ℝ) + 2) ≤ 2 / ((m : ℝ) + 2) := by
    have h0 : 2 / ((m : ℝ) + 2) = 1 / ((m : ℝ) + 2) + 1 / ((m : ℝ) + 2) := by ring
    linarith
  refine ⟨aeval (𝒯.lev (m + 1)).lv.S q, q3, ?_, q, (e.cert (m + 1) hq0 q2 (by positivity) qS).trans hcert⟩
  -- the mean of the two estimates
  set Δ := cj V (dl ((𝒯.K m).n + 1) U₁ U₂) with hΔ
  have h3 : (inner ℂ y (Δ x)).re =
      1 / 2 * ((inner ℂ (lm V y) (U₁ (lm V x))).re + (inner ℂ (lp' V y) (U₂ (lp' V x))).re) := by
    rw [hΔ, average V U₁ U₂ x y]
    have h4 : (2 : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h4, Complex.re_ofReal_mul, Complex.add_re]
  have h4 : (inner ℂ y (Δ x)).re - 𝒯.lam m / 2 * (‖x‖ * ‖y‖) ≤ (inner ℂ y (aeval (𝒯.lev (m + 1)).lv.S q x)).re := by
    have h5 : inner ℂ y (Δ x) - inner ℂ y (aeval (𝒯.lev (m + 1)).lv.S q x) =
        -inner ℂ y ((aeval (𝒯.lev (m + 1)).lv.S q - Δ) x) := by
      rw [sub_apply, inner_sub_right]
      ring
    have h6 : ‖inner ℂ y ((aeval (𝒯.lev (m + 1)).lv.S q - Δ) x)‖ ≤ ‖y‖ * (𝒯.lam m / 2 * ‖x‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right q4 (norm_nonneg _))) (norm_nonneg _))
    have h7 := (Complex.re_le_norm (inner ℂ y (Δ x) - inner ℂ y (aeval (𝒯.lev (m + 1)).lv.S q x)))
    rw [h5, norm_neg, ← h5, Complex.sub_re] at h7
    nlinarith
  have e1 := energy V x
  have e2 := energy V y
  have e3 := e.energy_sub m x a
  have e4 := e.energy_sub m y b
  have h5 := (𝒯.step m).half
  have h6 : ‖x‖ * ‖y‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  have h7 := 𝒯.lam_pos m
  unfold Emb.Est at h1 h2 ⊢
  have h8 : k * ((‖e.ι m (lm V x) - e.ι m a‖ ^ 2 + ‖e.ι m (lp' V x) - e.ι m a‖ ^ 2) +
      (‖e.ι m (lm V y) - e.ι m b‖ ^ 2 + ‖e.ι m (lp' V y) - e.ι m b‖ ^ 2)) ≤
      k * (2 * (‖e.ι (m + 1) x - e.ι m a‖ ^ 2 + ‖e.ι (m + 1) y - e.ι m b‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) hk
  have h9 : (lam₁ - 𝒯.lam m) * ((‖lm V x‖ ^ 2 + ‖lp' V x‖ ^ 2) + (‖lm V y‖ ^ 2 + ‖lp' V y‖ ^ 2)) ≤
      (lam₁ - 𝒯.lam m) * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h10 : 𝒯.lam m / 2 * (‖x‖ * ‖y‖) ≤ (𝒯.lam m - 𝒯.lam (m + 1)) * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
    mul_le_mul (by linarith) h6 (by positivity) (by linarith)
  nlinarith

/-- **Pairs of vectors.** Let `⟨q(T) v, w⟩ = 0` for all polynomials `q`. There are no `r > 0` and arbitrarily late test
steps such that all pairs `(z, z')` of the level with `z` near `v` and `z'` near `w`, up to `4 r`, are linked. -/
theorem Emb.no_pair {v w : H} (hvw : ∀ q : ℂ[X], inner ℂ w (aeval e.T q v) = 0) {r : ℝ} (hr : 0 < r)
    (hlink : ∀ N, ∃ n ≥ N, IsTest n (𝒯.lev n) (𝒯.lev (n + 1)) (𝒯.lam (n + 1)) (𝒯.K n) ∧
      ∀ z z' : (𝒯.lev n).lv.E, ‖e.ι n z - v‖ < 4 * r → ‖e.ι n z' - w‖ < 4 * r → Linked (𝒯.lev n).lv.lev z z') :
    False := by
  -- the level `n`
  obtain ⟨n₁, hn₁⟩ := e.dense v (r / 4) (by linarith)
  obtain ⟨n₂, hn₂⟩ := e.dense w (r / 4) (by linarith)
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (max (1 / r) (max (‖v‖ ^ 2 + ‖w‖ ^ 2) (max (‖v‖ + 2 * r) (‖w‖ + 2 * r))))
  obtain ⟨n, hn, ⟨-, ϖ, hϖ, hlam, hdet⟩, hlink'⟩ := hlink (n₁ + n₂ + n₃)
  have hn3 : (n₃ : ℝ) ≤ n := by exact_mod_cast (show n₃ ≤ n by omega)
  have hbig : max (1 / r) (max (‖v‖ ^ 2 + ‖w‖ ^ 2) (max (‖v‖ + 2 * r) (‖w‖ + 2 * r))) < (n : ℝ) :=
    lt_of_lt_of_le hn₃ hn3
  have b1 := lt_of_le_of_lt (le_max_left _ _) hbig
  have b2 := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hbig
  have b3 := lt_of_le_of_lt (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hbig
  have b4 := lt_of_le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hbig
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hη : 1 / ((n : ℝ) + 1) ≤ r := by
    rw [div_lt_iff₀ hr] at b1
    rw [div_le_iff₀ hn0]
    nlinarith
  obtain ⟨a, ha⟩ := hn₁ n (by omega)
  obtain ⟨b, hb⟩ := hn₂ n (by omega)
  set k := ϖ / r ^ 2 with hk
  have hk0 : 0 ≤ k := by positivity
  have hkr : k * r ^ 2 = ϖ := by rw [hk]; field_simp
  set lam₁ := 𝒯.lam (n + 1) with hlam₁
  -- the estimate at the level `n + 1`
  have hone : ∀ x y : (𝒯.lev (n + 1)).lv.E, ∃ U ∈ (𝒯.lev (n + 1)).W,
      e.Est (e.ι n a) (e.ι n b) ϖ k lam₁ (n + 1) x y U := by
    intro x y
    by_cases hxy : r ^ 2 ≤ ‖e.ι (n + 1) x - e.ι n a‖ ^ 2 + ‖e.ι (n + 1) y - e.ι n b‖ ^ 2
    · refine ⟨0, (𝒯.lev (n + 1)).lv.lev.zero_mem_WW _, ?_⟩
      unfold Emb.Est
      rw [sub_self, zero_mul, add_zero, zero_apply, inner_zero_right, Complex.zero_re, zero_add, ← hkr]
      exact mul_le_mul_of_nonneg_left hxy hk0
    · have hxy' := not_le.1 hxy
      have hx1 : ‖e.ι (n + 1) x - e.ι n a‖ < r := by
        refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
        nlinarith [sq_nonneg ‖e.ι (n + 1) y - e.ι n b‖]
      have hy1 : ‖e.ι (n + 1) y - e.ι n b‖ < r := by
        refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
        nlinarith [sq_nonneg ‖e.ι (n + 1) x - e.ι n a‖]
      have hdist : ∀ (x : (𝒯.lev (n + 1)).lv.E) (a : (𝒯.lev n).lv.E) (v : H), ‖e.ι n a - v‖ < r / 4 →
          ‖e.ι (n + 1) x - e.ι n a‖ < r → ‖x‖ ≤ ‖v‖ + 2 * r ∧
            (∀ z, ‖lm (𝒯.K n).V x - z‖ < 1 / ((n : ℝ) + 1) → ‖e.ι n z - v‖ < 4 * r) ∧
            ∀ z, ‖lp' (𝒯.K n).V x - z‖ < 1 / ((n : ℝ) + 1) → ‖e.ι n z - v‖ < 4 * r := by
        intro x a v ha hx
        have h1 : ‖x - 𝒯.J n a‖ < r := by
          rw [← (e.ι (n + 1)).norm_map, map_sub, e.ι_J]
          exact hx
        have h2 := norm_lm_le (𝒯.K n).V (x - 𝒯.J n a)
        have h3 : lm (𝒯.K n).V (𝒯.J n a) = a := lm_jmp _ a
        have h4 : lp' (𝒯.K n).V (𝒯.J n a) = a := lp'_jmp _ a
        rw [map_sub, map_sub, h3, h4] at h2
        have h5 : ∀ (u z : (𝒯.lev n).lv.E), ‖u - a‖ ≤ 3 / 2 * ‖x - 𝒯.J n a‖ → ‖u - z‖ < 1 / ((n : ℝ) + 1) →
            ‖e.ι n z - v‖ < 4 * r := fun u z hu hz => by
          have h6 : e.ι n z - v = -(e.ι n (u - z)) + e.ι n (u - a) + (e.ι n a - v) := by
            rw [map_sub, map_sub]
            abel
          have h7 : ‖e.ι n z - v‖ ≤ ‖u - z‖ + ‖u - a‖ + ‖e.ι n a - v‖ := by
            rw [h6]
            refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
            rw [norm_neg, (e.ι n).norm_map, (e.ι n).norm_map]
          linarith
        refine ⟨?_, fun z hz => h5 _ z h2.1 hz, fun z hz => h5 _ z h2.2 hz⟩
        have h6 : e.ι (n + 1) x = (e.ι (n + 1) x - e.ι n a) + (e.ι n a - v) + v := by abel
        have h7 : ‖x‖ ≤ ‖e.ι (n + 1) x - e.ι n a‖ + ‖e.ι n a - v‖ + ‖v‖ := by
          rw [← (e.ι (n + 1)).norm_map x]
          conv_lhs => rw [h6]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        linarith
      obtain ⟨c1, c2, -⟩ := hdist x a v ha hx1
      obtain ⟨d1, -, d2⟩ := hdist y b w hb hy1
      obtain ⟨U, hU, h1⟩ := hdet x y (by linarith) (by linarith) fun z z' hz hz' =>
        hlink' z z' (c2 z hz) (d2 z' hz')
      refine ⟨U, hU, ?_⟩
      unfold Emb.Est
      rw [sub_self, zero_mul, add_zero]
      have : 0 ≤ k * (‖e.ι (n + 1) x - e.ι n a‖ ^ 2 + ‖e.ι (n + 1) y - e.ι n b‖ ^ 2) := by positivity
      linarith
  -- the estimate at all later levels
  have hlam_anti : ∀ m ≥ n + 1, 𝒯.lam m ≤ lam₁ := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      have h1 := (𝒯.step m).half
      have h2 := 𝒯.lam_pos m
      linarith
  have hall : ∀ m ≥ n + 1, ∀ x y : (𝒯.lev m).lv.E, ∃ U ∈ (𝒯.lev m).W,
      e.Est (e.ι n a) (e.ι n b) ϖ k lam₁ m x y U := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact hone
    | succ m hm ih =>
      obtain ⟨a', ha'⟩ : ∃ x, e.ι m x = e.ι n a := ⟨_, e.ι_JJ n m (by omega) a⟩
      obtain ⟨b', hb'⟩ : ∃ x, e.ι m x = e.ι n b := ⟨_, e.ι_JJ n m (by omega) b⟩
      intro x y
      rw [← ha', ← hb'] at ih ⊢
      obtain ⟨U, hU, h1, -⟩ := e.step_two hk0 (hlam_anti m hm) a' b' ih x y
      exact ⟨U, hU, h1⟩
  have hlate : ∀ m ≥ n + 1, ϖ ≤ (‖e.ι (m + 1) (e.P (m + 1) v) - v‖ * ‖w‖ + ‖v‖ * ‖e.ι (m + 1) (e.P (m + 1) w) - w‖ +
      2 / ((m : ℝ) + 2) * ‖v‖ * ‖w‖) + k * (‖e.ι (m + 1) (e.P (m + 1) v) - e.ι n a‖ ^ 2 +
        ‖e.ι (m + 1) (e.P (m + 1) w) - e.ι n b‖ ^ 2) + lam₁ * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    intro m hm
    obtain ⟨a', ha'⟩ : ∃ x, e.ι m x = e.ι n a := ⟨_, e.ι_JJ n m (by omega) a⟩
    obtain ⟨b', hb'⟩ : ∃ x, e.ι m x = e.ι n b := ⟨_, e.ι_JJ n m (by omega) b⟩
    have ih := hall m hm
    rw [← ha', ← hb'] at ih
    set x := e.P (m + 1) v with hx
    set y := e.P (m + 1) w with hy
    obtain ⟨U, hU, h1, q, h2⟩ := e.step_two hk0 (hlam_anti m hm) a' b' ih x y
    rw [ha', hb'] at h1
    unfold Emb.Est at h1
    have hx1 : ‖x‖ ≤ ‖v‖ := e.norm_P_le _ v
    have hy1 : ‖y‖ ≤ ‖w‖ := e.norm_P_le _ w
    have hhat : ‖e.hat (m + 1) U‖ ≤ 1 := (e.norm_hat_le _ _).trans hU.1
    have h3 : (inner ℂ y (U x)).re ≤ ‖e.ι (m + 1) x - v‖ * ‖w‖ + ‖v‖ * ‖e.ι (m + 1) y - w‖ +
        2 / ((m : ℝ) + 2) * ‖v‖ * ‖w‖ := by
      have h4 : inner ℂ y (U x) = inner ℂ (e.ι (m + 1) y) (e.hat (m + 1) U (e.ι (m + 1) x - v)) +
          inner ℂ (e.ι (m + 1) y - w) (e.hat (m + 1) U v) + inner ℂ w ((e.hat (m + 1) U - aeval e.T q) v) := by
        rw [← (e.ι (m + 1)).inner_map_map y, ← e.hat_self, map_sub, inner_sub_right, inner_sub_left, sub_apply,
          inner_sub_right, hvw q]
        ring
      have h5 : ‖inner ℂ (e.ι (m + 1) y) (e.hat (m + 1) U (e.ι (m + 1) x - v))‖ ≤ ‖e.ι (m + 1) x - v‖ * ‖w‖ := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [(e.ι _).norm_map, mul_comm]
        refine mul_le_mul ?_ hy1 (norm_nonneg _) (norm_nonneg _)
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hhat)
      have h6 : ‖inner ℂ (e.ι (m + 1) y - w) (e.hat (m + 1) U v)‖ ≤ ‖v‖ * ‖e.ι (m + 1) y - w‖ := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hhat)
      have h7 : ‖inner ℂ w ((e.hat (m + 1) U - aeval e.T q) v)‖ ≤ 2 / ((m : ℝ) + 2) * ‖v‖ * ‖w‖ := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
      rw [h4]
      refine (Complex.re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) h7))
      exact add_le_add h5 h6
    have h8 : (lam₁ - 𝒯.lam (m + 1)) * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ lam₁ * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
      have h9 := 𝒯.lam_pos (m + 1)
      have h10 := 𝒯.lam_pos (n + 1)
      refine mul_le_mul (by linarith) ?_ (by positivity) h10.le
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx1 2) (pow_le_pow_left₀ (norm_nonneg _) hy1 2)
    linarith
  -- the limit
  have t1 : Tendsto (fun m => e.ι (m + 1) (e.P (m + 1) v)) atTop (𝓝 v) := (e.tendsto_P v).comp (tendsto_add_atTop_nat 1)
  have t2 : Tendsto (fun m => e.ι (m + 1) (e.P (m + 1) w)) atTop (𝓝 w) := (e.tendsto_P w).comp (tendsto_add_atTop_nat 1)
  have t3 : Tendsto (fun m : ℕ => 2 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := h1.inv_tendsto_atTop.const_mul 2
    rw [mul_zero] at h2
    exact h2
  have t4 := ((((t1.sub_const v).norm.mul_const ‖w‖).add ((t2.sub_const w).norm.const_mul ‖v‖)).add
    ((t3.mul_const ‖v‖).mul_const ‖w‖)).add
      ((((t1.sub_const (e.ι n a)).norm.pow 2).add ((t2.sub_const (e.ι n b)).norm.pow 2)).const_mul k)
  have t5 := t4.add_const (lam₁ * (‖v‖ ^ 2 + ‖w‖ ^ 2))
  have hfin := ge_of_tendsto t5 (by
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    exact hlate m hm)
  rw [sub_self, sub_self, norm_zero, zero_mul, mul_zero, zero_mul, zero_mul, add_zero, add_zero, zero_add] at hfin
  have f1 : ‖v - e.ι n a‖ ^ 2 ≤ (r / 4) ^ 2 := by
    rw [norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) ha.le 2
  have f2 : ‖w - e.ι n b‖ ^ 2 ≤ (r / 4) ^ 2 := by
    rw [norm_sub_rev]
    exact pow_le_pow_left₀ (norm_nonneg _) hb.le 2
  have f3 : k * (‖v - e.ι n a‖ ^ 2 + ‖w - e.ι n b‖ ^ 2) ≤ ϖ / 8 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add f1 f2) hk0).trans (le_of_eq ?_)
    rw [← hkr]
    ring
  have f4 : lam₁ * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ϖ / 4 := by
    have h1 : lam₁ * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ϖ / (4 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) :=
      mul_le_mul hlam (by linarith) (by positivity) (by positivity)
    refine h1.trans (le_of_eq ?_)
    field_simp
  linarith


end Pairs

section Exclusion

variable {en : ℕ → L} {ζ : ℕ → ℂ} {𝒮 : Sched Sig en ζ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (e : Emb 𝒮.tow H)

theorem linked_of_late {B : Set L} (hB : IsWayBelowBasis B) {a : L} {v w : H} (ha : WayBelow a (least e v))
    {m : ℕ} {i : (𝒮.tow.lev m).I} (hi : (𝒮.tow.lev m).lab i = a) {g : (𝒮.tow.lev m).lv.E}
    (hg : (𝒮.tow.lev m).lv.lev.pr i g = g) (hgw : inner ℂ (e.ι m g) w ≠ 0) :
    ∃ r > 0, ∀ N, ∃ n ≥ N, IsTest n (𝒮.tow.lev n) (𝒮.tow.lev (n + 1)) (𝒮.tow.lam (n + 1)) (𝒮.tow.K n) ∧
      ∀ z z' : (𝒮.tow.lev n).lv.E, ‖e.ι n z - v‖ < 4 * r → ‖e.ι n z' - w‖ < 4 * r →
        Linked (𝒮.tow.lev n).lv.lev z z' := by
  classical
  obtain ⟨η, hη, n₀, hn₀⟩ := late e hB ha
  have hc : 0 < ‖inner ℂ (e.ι m g) w‖ := norm_pos_iff.2 hgw
  set c := ‖inner ℂ (e.ι m g) w‖ with hc'
  have hg0 : 0 < ‖g‖ + 1 := by positivity
  set r : ℝ := min (η / 4) (min 1 (c / (‖g‖ + 1) / 16)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : 4 * r ≤ η := by have := min_le_left (η / 4) (min 1 (c / (‖g‖ + 1) / 16)); linarith
  have hr2 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : 4 * r * (‖g‖ + 1) ≤ c / 4 := by
    have h1 : r ≤ c / (‖g‖ + 1) / 16 := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ hg0] at h1
    linarith
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (4 * ((‖g‖ + 1) * (‖w‖ + 4)) / c)
  refine ⟨r, hr0, fun N => ?_⟩
  obtain ⟨s, h1, h2, -⟩ := 𝒮.exists_cycle (max (max N m) (max n₀ n₁))
  have hs1 : N ≤ s := (le_max_left N m).trans ((le_max_left _ _).trans h1)
  have hs2 : m ≤ s + 1 := ((le_max_right N m).trans ((le_max_left _ _).trans h1)).trans (Nat.le_succ s)
  have hs3 : n₀ ≤ s := (le_max_left n₀ n₁).trans ((le_max_right _ _).trans h1)
  have hs4 : n₁ ≤ s := (le_max_right n₀ n₁).trans ((le_max_right _ _).trans h1)
  obtain ⟨t, ht, htest, hbij, hrel, -⟩ := 𝒮.cycle h2
  refine ⟨t, by omega, htest, fun z z' hz hz' => ?_⟩
  let 𝔏 := 𝒮.tow.lev t
  let φ := 𝒮.tow.incl (s + 1) t ht
  -- the blocks in which `z` has a component
  let J : Finset (𝒮.tow.lev (s + 1)).I := Finset.univ.filter fun j => 𝔏.lv.lev.pr (φ j) z ≠ 0
  have hlab : ∀ j, 𝔏.lab (φ j) = (𝒮.tow.lev (s + 1)).lab j := fun j => 𝒮.tow.lab_incl (s + 1) t ht j
  have haJ : WayBelow a (J.sup (𝒮.tow.lev (s + 1)).lab) := by
    by_contra hcon
    have h3 := hn₀ t (by omega) _ hcon z fun k hk => by
      by_contra h4
      obtain ⟨j, rfl⟩ := hbij.2 k
      refine hk ((𝔏.low_lt (φ j)).le.trans ?_)
      rw [hlab]
      exact Finset.le_sup (f := (𝒮.tow.lev (s + 1)).lab) (Finset.mem_filter.2 ⟨Finset.mem_univ j, h4⟩)
    linarith
  set i' := 𝒮.tow.incl m (s + 1) hs2 i with hi'
  have hlab' : (𝒮.tow.lev (s + 1)).lab i' = a := by rw [← hi]; exact 𝒮.tow.lab_incl m (s + 1) hs2 i
  have hJ0 : J.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h3
    rw [h3, Finset.sup_empty] at haJ
    exact (𝒮.tow.lev (s + 1)).lab_ne i' (by rw [hlab']; exact le_bot_iff.1 haJ.le)
  obtain ⟨g', h3, h4⟩ := hrel (i', J) ⟨hJ0, by change (𝒮.tow.lev (s + 1)).lab i' ≤ _; rw [hlab']; exact haJ.le⟩
    (𝒮.tow.JJ m (s + 1) hs2 g) (𝒮.tow.JJ_block m (s + 1) hs2 hg)
  rw [(𝒮.tow.JJ m (s + 1) hs2).norm_map] at h4
  by_contra hcon
  -- otherwise all `g' j` are orthogonal to `z'`
  have h5 : inner ℂ (∑ j ∈ J, g' j) z' = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j hj => ?_
    by_contra h6
    exact hcon ⟨φ j, g' j, (Finset.mem_filter.1 hj).2, h3 j hj, h6⟩
  set G := 𝒮.tow.JJ (s + 1) t ht (𝒮.tow.JJ m (s + 1) hs2 g) with hG
  have hGι : e.ι t G = e.ι m g := by rw [hG, e.ι_JJ, e.ι_JJ]
  have h6 : inner ℂ (e.ι m g) w = inner ℂ (G - ∑ j ∈ J, g' j) z' - inner ℂ (e.ι m g) (e.ι t z' - w) := by
    rw [inner_sub_left, h5, sub_zero, inner_sub_right, ← hGι, (e.ι t).inner_map_map]
    ring
  have hw' : ‖z'‖ ≤ ‖w‖ + 4 := by
    have h7 : ‖e.ι t z'‖ ≤ ‖e.ι t z' - w‖ + ‖w‖ := by simpa using norm_add_le (e.ι t z' - w) w
    rw [(e.ι t).norm_map] at h7
    linarith
  have ht0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have h7 : ‖inner ℂ (G - ∑ j ∈ J, g' j) z'‖ ≤ c / 4 := by
    refine (norm_inner_le_norm _ _).trans ?_
    have h8 : ‖G - ∑ j ∈ J, g' j‖ ≤ 1 / ((t : ℝ) + 1) * (‖g‖ + 1) := by
      refine h4.trans ((mul_le_mul_of_nonneg_right (rg_le t) (norm_nonneg _)).trans ?_)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (mul_le_mul h8 hw' (norm_nonneg _) (by positivity)).trans ?_
    have h9 : (n₁ : ℝ) ≤ t := by exact_mod_cast (by omega : n₁ ≤ t)
    rw [div_lt_iff₀ hc] at hn₁
    have h10 : 4 * ((‖g‖ + 1) * (‖w‖ + 4)) ≤ ((t : ℝ) + 1) * c := by nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_div_iff₀ ht0 (by norm_num)]
    linarith
  have h8 : ‖inner ℂ (e.ι m g) (e.ι t z' - w)‖ ≤ c / 4 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(e.ι m).norm_map]
    refine le_trans ?_ hr3
    have h9 := mul_le_mul (show ‖g‖ ≤ ‖g‖ + 1 by linarith) hz'.le (norm_nonneg _) hg0.le
    linarith
  have h9 : c ≤ c / 4 + c / 4 := by
    calc c = ‖inner ℂ (G - ∑ j ∈ J, g' j) z' - inner ℂ (e.ι m g) (e.ι t z' - w)‖ := by rw [← h6]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h7 h8)
  linarith

variable {B : Set L} (hB : IsWayBelowBasis B) (hen : ∀ b ∈ B, b ≠ ⊥ → ∃ c, en c = b)
include hB hen

/-- If all blocks with label `a`, of all levels, are mapped into `N`, then `HF a ≤ N`. -/
theorem HF_le_of_block {N : Submodule ℂ H} (hNc : IsClosed (N : Set H)) {a : L} {c : ℕ} (hc : en c = a)
    (h : ∀ m (i : (𝒮.tow.lev m).I), (𝒮.tow.lev m).lab i = a → ∀ g, (𝒮.tow.lev m).lv.lev.pr i g = g → e.ι m g ∈ N) :
    HF e a ≤ N := by
  intro y hy
  obtain ⟨n₁, hn₁⟩ := exists_label 𝒮 c
  refine HF_induction e (p := fun y => y ∈ N) hNc 0 (fun m _ x hx => ?_) hy
  rw [← (𝒮.tow.lev m).lv.lev.sum_pr_apply x, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : (𝒮.tow.lev m).lab i ≤ a
  swap
  · rw [hx i hi, map_zero]
    exact Submodule.zero_mem _
  set x₁ := (𝒮.tow.lev m).lv.lev.pr i x with hx₁
  have hx₁i : (𝒮.tow.lev m).lv.lev.pr i x₁ = x₁ := (𝒮.tow.lev m).lv.lev.pr_idem i x
  have key : e.ι m x₁ ∈ closure (N : Set H) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((‖x₁‖ + 1) / ε)
    obtain ⟨s, h1, h2, -⟩ := 𝒮.exists_cycle (m + n₁ + n₂)
    have hs1 : m ≤ s + 1 := by omega
    obtain ⟨t, ht, -, -, hrel, -⟩ := 𝒮.cycle h2
    obtain ⟨j, hj⟩ := hn₁ (s + 1) (by omega)
    have hp : (𝒮.tow.lev (s + 1)).Pair (𝒮.tow.incl m (s + 1) hs1 i, {j}) := by
      refine ⟨Finset.singleton_nonempty j, ?_⟩
      have h3 := 𝒮.tow.lab_incl m (s + 1) hs1 i
      have h4 : ({j} : Finset (𝒮.tow.lev (s + 1)).I).sup (𝒮.tow.lev (s + 1)).lab = (𝒮.tow.lev (s + 1)).lab j :=
        Finset.sup_singleton
      exact h3.le.trans (by rw [h4, hj, hc]; exact hi)
    obtain ⟨g', h3, h4⟩ := hrel _ hp (𝒮.tow.JJ m (s + 1) hs1 x₁) (𝒮.tow.JJ_block m (s + 1) hs1 hx₁i)
    have h5 : ∑ j' ∈ ({j} : Finset (𝒮.tow.lev (s + 1)).I), g' j' = g' j := Finset.sum_singleton _ _
    have h4' : ‖𝒮.tow.JJ (s + 1) t ht (𝒮.tow.JJ m (s + 1) hs1 x₁) - g' j‖ ≤ rg t * ‖𝒮.tow.JJ m (s + 1) hs1 x₁‖ := by
      rw [← h5]
      exact h4
    refine ⟨e.ι t (g' j), h t _ ?_ _ (h3 j (Finset.mem_singleton_self j)), ?_⟩
    · have h5 := 𝒮.tow.lab_incl (s + 1) t ht j
      rw [h5, hj, hc]
    · rw [dist_eq_norm, ← e.ι_JJ m (s + 1) hs1 x₁, ← e.ι_JJ (s + 1) t ht, ← map_sub, (e.ι t).norm_map]
      refine lt_of_le_of_lt h4' ?_
      rw [(𝒮.tow.JJ m (s + 1) hs1).norm_map]
      have h5 : (n₂ : ℝ) ≤ t := by exact_mod_cast (by omega : n₂ ≤ t)
      have h6 : 0 < (t : ℝ) + 1 := by positivity
      have h7 : (‖x₁‖ + 1) < ε * ((t : ℝ) + 1) := by
        rw [div_lt_iff₀ hε] at hn₂
        nlinarith
      calc rg t * ‖x₁‖ ≤ 1 / ((t : ℝ) + 1) * ‖x₁‖ := mul_le_mul_of_nonneg_right (rg_le t) (norm_nonneg _)
        _ < ε := by
          rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ h6]
          linarith
  rwa [hNc.closure_eq] at key

/-- **Every closed invariant subspace is some `HF f`.** -/
theorem lat_eq {N : Submodule ℂ H} (hN : N ∈ Lat e.T) : ∃ f, HF e f = N := by
  have hNc : CompleteSpace N := hN.1.completeSpace_coe
  refine ⟨sSup {f | HF e f ≤ N}, le_antisymm (HF_sSup_le e hB hen hN.1 fun _ hf => hf) fun v hv => ?_⟩
  set f₀ := sSup {f | HF e f ≤ N} with hf₀
  by_contra hcon
  have h1 : ¬ least e v ≤ f₀ := fun h => hcon (HF_mono e h (mem_HF_least e v))
  obtain ⟨a, haB, ha1, ha2⟩ : ∃ a ∈ B, WayBelow a (least e v) ∧ ¬ a ≤ f₀ := by
    by_contra hcon
    push Not at hcon
    exact h1 ((hB _).2.2.2 fun a ha => hcon a ha.1 ha.2)
  obtain ⟨c, hc⟩ := hen a haB fun h => ha2 (h ▸ bot_le)
  -- a vector of a block with label `a` that is not in `N`
  obtain ⟨m, i, hi, g, hg, hgN⟩ : ∃ m, ∃ i : (𝒮.tow.lev m).I, (𝒮.tow.lev m).lab i = a ∧
      ∃ g, (𝒮.tow.lev m).lv.lev.pr i g = g ∧ e.ι m g ∉ N := by
    by_contra hcon
    push Not at hcon
    exact ha2 (le_sSup (HF_le_of_block e hB hen hN.1 hc hcon))
  obtain ⟨w, hw, hgw⟩ : ∃ w ∈ Nᗮ, inner ℂ (e.ι m g) w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hgN ?_
    rw [← N.orthogonal_orthogonal]
    exact (Submodule.mem_orthogonal' _ _).2 hcon
  obtain ⟨r, hr, hlink⟩ := linked_of_late e hB ha1 hi hg hgw
  exact e.no_pair (v := v) (w := w)
    (fun q => Submodule.inner_left_of_mem_orthogonal (Op.aeval_mem hN.2 q v hv) hw) hr hlink

/-- **The lattice of the limit operator** is isomorphic to `L`. -/
theorem exists_iso : ∃ E : L ≃o ↥(Lat e.T), ∀ f, (E f : Submodule ℂ H) = HF e f := by
  let g : L → ↥(Lat e.T) := fun f => ⟨HF e f, HF_mem_Lat e f⟩
  have hg : Function.Bijective g := by
    refine ⟨fun f f' h => ?_, fun N => ?_⟩
    · have h1 : HF e f = HF e f' := congrArg Subtype.val h
      exact le_antisymm ((HF_le_iff e hB hen).1 h1.le) ((HF_le_iff e hB hen).1 h1.ge)
    · obtain ⟨f, hf⟩ := lat_eq e hB hen N.2
      exact ⟨f, Subtype.ext hf⟩
  exact ⟨{ toEquiv := Equiv.ofBijective g hg, map_rel_iff' := fun {f f'} => HF_le_iff e hB hen }, fun _ => rfl⟩

end Exclusion

end FinInv.ContLat
