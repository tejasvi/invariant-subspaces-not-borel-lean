import FinInv.SpecCompLatN
import FinInv.CompLatNComm
import FinInv.CompLatRun

/-!
# Constants of a level for operators that commute with it

This file contains the constants that are used in Section 8 of T. S. Tomar, "Compact lattices of invariant subspaces",
version 3. They depend on one level `L = (E, S)`, on its number `n` and on `Σ` only. According to the paper the choice
of such constants follows W. Yuan and Z. Ren; `CoefB` replaces (5.4).

* `NearComm L β γ`: an operator `D` on `E` with `‖D‖ ≤ 1` whose commutators with `S` and with the elements of `𝒥(E)₁`
  have norm at most `β` has distance at most `γ` from an operator of norm at most `1` that commutes with `S` and
  `𝒥(E)₁`.
  `exists_nearComm`: for every `γ > 0` there is such a `β > 0`, by compactness of the unit ball.
* `CoefB L K`: if `C = b₀ + b₁ S + ∑_p g_p(S) pr_p` with `z² ∣ g_p` has norm at most `2`, then `|b₀| ≤ 2`, and `K` is a
  bound for `|b₁| + ‖∑_p g_p(S) pr_p‖ + 1`. `exists_coefB`: there is such a `K` if the blocks have dimension at least
  `2`. Indeed `C` acts as `b₀` on `S^{d-1} v_p`, and `b₁` is a coordinate of `C v_p`.
* `OkC`: the conditions on `λ` for the level `n`. `exists_okC`: they hold if `λ` is below a bound that depends on the
  level.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Filter Topology Polynomial FinInv.Base0 FinInv.Q81 ISP.Base41

section Level

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Almost commuting operators are close to commuting operators. -/
def NearComm (L : Lv I) (β γ : ℝ) : Prop :=
  ∀ D : L.E →L[ℂ] L.E, ‖D‖ ≤ 1 → ‖D * L.S - L.S * D‖ ≤ β → (∀ G ∈ L.lev.WW 2, ‖D * G - G * D‖ ≤ β) →
    ∃ D₁ : L.E →L[ℂ] L.E, ‖D₁‖ ≤ 1 ∧ ‖D - D₁‖ ≤ γ ∧ D₁ * L.S = L.S * D₁ ∧ ∀ G ∈ L.lev.WW 2, D₁ * G = G * D₁

theorem exists_nearComm (L : Lv I) {γ : ℝ} (hγ : 0 < γ) : ∃ β : ℝ, 0 < β ∧ NearComm L β γ := by
  by_contra hcon
  have h1 : ∀ k : ℕ, ¬ NearComm L (1 / ((k : ℝ) + 1)) γ := fun k h => hcon ⟨_, Nat.one_div_pos_of_nat, h⟩
  unfold NearComm at h1
  push Not at h1
  choose D hD hDS hDG hfar using h1
  have _ : ProperSpace (L.E →L[ℂ] L.E) := FiniteDimensional.proper ℂ _
  obtain ⟨D₁, hD₁, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : L.E →L[ℂ] L.E) 1).tendsto_subseq
    (x := D) fun k => mem_closedBall_zero_iff.2 (hD k)
  have hD₁' : ‖D₁‖ ≤ 1 := mem_closedBall_zero_iff.1 hD₁
  have h0 : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have key : ∀ G : L.E →L[ℂ] L.E, (∀ k, ‖D k * G - G * D k‖ ≤ 1 / ((k : ℝ) + 1)) → D₁ * G = G * D₁ := fun G hG => by
    have h2 : Tendsto (fun k => D (φ k) * G - G * D (φ k)) atTop (𝓝 (D₁ * G - G * D₁)) :=
      (hlim.mul_const G).sub (hlim.const_mul G)
    exact sub_eq_zero.1 (tendsto_nhds_unique h2 (squeeze_zero_norm (fun k => hG (φ k)) h0))
  have h3 := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually_le_const hγ
  obtain ⟨k, hk⟩ := h3.exists
  obtain ⟨G, hG, h4⟩ := hfar (φ k) D₁ hD₁' hk (key L.S hDS)
  exact h4 (key G fun k => hDG k G hG)

/-- Bounds for the coefficients. -/
def CoefB (L : Lv I) (K : ℝ) : Prop :=
  ∀ (b₀ b₁ : ℂ) (g : I → ℂ[X]), (∀ p, X ^ 2 ∣ g p) → ‖comb L b₀ b₁ g‖ ≤ 2 →
    ‖b₀‖ ≤ 2 ∧ ‖b₁‖ + (‖∑ p, aeval L.S (g p) * L.lev.pr p‖ + 1) ≤ K

theorem comb_apply (L : Lv I) (b₀ b₁ : ℂ) (g : I → ℂ[X]) (x : L.E) :
    comb L b₀ b₁ g x = b₀ • x + b₁ • L.S x + (∑ p, aeval L.S (g p) * L.lev.pr p) x := rfl

/-- The last summand on the block `p`. -/
theorem sum_block (L : Lv I) {g : I → ℂ[X]} (hg : ∀ p, X ^ 2 ∣ g p) (p : I) (l : ℕ) :
    ∃ z : L.E, (∑ q, aeval L.S (g q) * L.lev.pr q) ((L.S ^ l) (L.v p)) = (L.S ^ l) (L.S (L.S z)) := by
  obtain ⟨r, hr⟩ := hg p
  refine ⟨aeval L.S r (L.v p), ?_⟩
  rw [sum_apply, Finset.sum_eq_single p]
  · rw [clm_mul_apply, L.lev.pr_pow, ite_eq_left rfl, hr, ← aeval_X_pow_apply, ← aeval_mul_apply,
      show X ^ 2 * r * X ^ l = X ^ l * (X * (X * r)) by ring, aeval_mul_apply, aeval_mul_apply, aeval_mul_apply,
      aeval_X, aeval_X_pow_apply]
  · intro q _ hq
    rw [clm_mul_apply, L.lev.pr_pow, ite_eq_right hq.symm, map_zero]
  · exact fun hp => absurd (Finset.mem_univ p) hp

theorem exists_coefB [Nonempty I] (L : Lv I) (hd : 2 ≤ L.d) : ∃ K : ℝ, 0 < K ∧ CoefB L K := by
  obtain ⟨p⟩ := ‹Nonempty I›
  obtain ⟨k, hk⟩ : ∃ k, k = ‖coo L.lev p 1 (by omega)‖ * (2 * ‖L.v p‖) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by
    rw [hk]
    positivity
  refine ⟨k + (4 + k + 1), by positivity, fun b₀ b₁ g hg hC => ?_⟩
  -- the eigenvalue
  have h0 : ‖b₀‖ ≤ 2 := by
    obtain ⟨u, hu⟩ : ∃ u, u = (L.S ^ (L.d - 1)) (L.v p) := ⟨_, rfl⟩
    have hu0 : u ≠ 0 := by
      rw [hu]
      exact L.lev.li.ne_zero (p, ⟨L.d - 1, by omega⟩)
    have h1 : L.S u = 0 := by
      rw [hu, ← pow_succ_apply]
      exact pow_apply_eq_zero L.lev.pow (by omega) _
    have h2 : (∑ q, aeval L.S (g q) * L.lev.pr q) u = 0 := by
      obtain ⟨z, hz⟩ := sum_block L hg p (L.d - 1)
      have h3 : L.S (L.S z) = (L.S ^ 2) z := by rw [pow_succ_apply, pow_one]
      rw [hu, hz, h3, ← pow_add_apply]
      exact pow_apply_eq_zero L.lev.pow (by omega) _
    have h3 := (comb L b₀ b₁ g).le_of_opNorm_le hC u
    rw [comb_apply, h1, h2, smul_zero, add_zero, add_zero, norm_smul] at h3
    exact le_of_mul_le_mul_right h3 (norm_pos_iff.2 hu0)
  -- the second coefficient
  have h1 : ‖b₁‖ ≤ k := by
    obtain ⟨z, hz⟩ := sum_block L hg p 0
    have h2 : coo L.lev p 1 (by omega) (comb L b₀ b₁ g (L.v p)) = b₁ := by
      have h3 : (∑ q, aeval L.S (g q) * L.lev.pr q) (L.v p) = L.S (L.S z) := hz
      rw [comb_apply, h3, map_add, map_add, map_smul, map_smul, coo_v, coo_Sv, coo_SS L.lev p 1 _ (by omega),
        ite_eq_right fun h => zero_ne_one h.2, ite_eq_left ⟨rfl, rfl⟩, smul_zero, zero_add, add_zero, smul_eq_mul,
        mul_one]
    rw [← h2, hk]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
      ((comb L b₀ b₁ g).le_of_opNorm_le hC _) (norm_nonneg _))
  refine ⟨h0, add_le_add h1 (add_le_add ?_ le_rfl)⟩
  have h2 : ∑ p, aeval L.S (g p) * L.lev.pr p = comb L b₀ b₁ g - b₀ • 1 - b₁ • L.S := by
    unfold comb
    abel
  rw [h2]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)
  · have h3 : ‖b₀ • (1 : L.E →L[ℂ] L.E)‖ ≤ 2 := by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans h0
    linarith
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) L.lev.norm.le).trans h1

/-- The conditions on `λ` for a level. -/
def OkC (Sig : Set ℂ) (n : ℕ) (L : Lv I) (lam : ℝ) : Prop :=
  2 ≤ L.d → ∃ (β K η : ℝ) (z : ℂ[X]), NearComm L β (1 / ((n : ℝ) + 1)) ∧ CoefB L K ∧ 0 ≤ η ∧ 2 * η ≤ β ∧
    K * η ≤ 1 / ((n : ℝ) + 1) ∧ z.coeff 0 = 0 ∧ aeval L.S z = L.S ∧ (∀ w ∈ Sig, ‖z.eval w‖ ≤ η / 2) ∧
      wt z * lam ≤ η / 2 ∧ 5 / 2 * lam ≤ η

theorem exists_okC [Nonempty I] {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (n : ℕ) (L : Lv I) : ∃ b : ℝ, 0 < b ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ b → OkC Sig n L lam := by
  by_cases hd : 2 ≤ L.d
  · have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨β, hβ, h1⟩ := exists_nearComm L hn
    obtain ⟨K, hK, h2⟩ := exists_coefB L hd
    obtain ⟨η, hη, h3, h4⟩ : ∃ η : ℝ, 0 < η ∧ 2 * η ≤ β ∧ K * η ≤ 1 / ((n : ℝ) + 1) := by
      refine ⟨min (β / 2) (1 / ((n : ℝ) + 1) / K), lt_min (by positivity) (by positivity), ?_, ?_⟩
      · have := min_le_left (β / 2) (1 / ((n : ℝ) + 1) / K)
        linarith
      · have := min_le_right (β / 2) (1 / ((n : ℝ) + 1) / K)
        rwa [le_div_iff₀ hK, mul_comm] at this
    obtain ⟨z, hz1, hz2⟩ := hJ (L.d + 1) (η / 2) (by positivity) X (by rw [eval_X])
    rw [C_0, sub_zero] at hz1
    have h5 : z.coeff 0 = 0 := by
      have h6 := X_pow_dvd_iff.1 hz1 0 (by omega)
      rwa [coeff_sub, coeff_X_zero, sub_zero] at h6
    have h6 : aeval L.S z = L.S := by
      obtain ⟨r, hr⟩ := hz1
      have h7 : z = X ^ (L.d + 1) * r + X := by rw [← hr, sub_add_cancel]
      rw [h7, map_add, map_mul, map_pow, aeval_X, pow_eq_zero_of_ge L.lev.pow (Nat.le_succ _), zero_mul, zero_add]
    have hw := wt_nonneg z
    refine ⟨min (η / 2 / (wt z + 1)) (2 / 5 * η), lt_min (by positivity) (by positivity), fun lam hl0 hl _ =>
      ⟨β, K, η, z, h1, h2, hη.le, h3, h4, h5, h6, hz2, ?_, ?_⟩⟩
    · have h7 := hl.trans (min_le_left _ _)
      rw [le_div_iff₀ (by positivity)] at h7
      linarith
    · have h7 := hl.trans (min_le_right _ _)
      linarith
  · exact ⟨1, one_pos, fun _ _ _ h => absurd h hd⟩

end Level

end FinInv.CompLat
