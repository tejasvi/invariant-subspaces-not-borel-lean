import FinInv.CompLatAppend

/-!
# The space `D` and the coefficients

* `exists_module`: for `0 < h < 1` there is a space `D` with a cyclic nilpotent operator `z` of norm at most `h`. This
  is `ℂ[z]/(z^d)` with the norm of an `h`-space in T. S. Tomar, "Compact lattices of invariant subspaces", version 3.
* `exists_coeff`: every element of `𝒥(E)₁` (`IsLevel.WW 2`) is `∑_p g_p(S) pr_p` with polynomials `g_p` that are
  divisible by `z²` and have bounded coefficients. So `g_p(z)` is small on `D` if `h` is small.
* `act_near`: for an array, the operator that acts on the copies by `g_τ(z)` is close to the operator that acts on
  `E^A` by `∑_p g_{(α,p)}(S) pr_p` and is `0` on the other copies.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 FinInv.ContLat ISP.Base41 Classical

section Module

theorem shift_pow (m k : ℕ) (x : Cop ℂ m) (j : Fin (m + 1)) (hj : (j : ℕ) < k) : (sh ℂ m ^ k) x j = 0 := by
  induction k generalizing j with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    rw [pow_succ_apply]
    refine Fin.cases (fun _ => sh_zero _) (fun i hi => ?_) j hj
    rw [sh_succ]
    exact ih _ (Nat.lt_of_succ_lt_succ hi)

theorem shift_emb (m : ℕ) (l : ℕ) (hl : l < m + 1) :
    (sh ℂ m ^ l) (emb 0 (1 : ℂ)) = (emb ⟨l, hl⟩ (1 : ℂ) : Cop ℂ m) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [pow_succ_apply, ih (by omega)]
    refine Cop.ext fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [sh_zero, emb_ne fun h => absurd (Fin.ext_iff.1 h) (Nat.succ_ne_zero l).symm]
    · rw [sh_succ]
      by_cases hi : (i : ℕ) = l
      · have h1 : i.castSucc = ⟨l, by omega⟩ := Fin.ext hi
        have h2 : i.succ = ⟨l + 1, hl⟩ := Fin.ext (by rw [Fin.val_succ, hi])
        rw [h1, h2, emb_self, emb_self]
      · rw [emb_ne fun h => hi (Fin.ext_iff.1 h), emb_ne fun h => hi (Nat.succ_injective (Fin.ext_iff.1 h))]

/-- **The space `D`.** -/
theorem exists_module {d : ℕ} (hd : 0 < d) {h : ℝ} (hh : 0 < h) (hh1 : h < 1) :
    ∃ (D : Type) (_ : NormedAddCommGroup D) (_ : InnerProductSpace ℂ D) (_ : FiniteDimensional ℂ D) (z : D →L[ℂ] D)
      (u : Unit → D), IsLevel z u d ∧ ‖z‖ ≤ h := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
  have hz : ‖(h : ℂ) • sh ℂ m‖ ≤ h := norm_smul_sh_le hh.le
  refine ⟨Cop ℂ m, inferInstance, inferInstance, inferInstance, (h : ℂ) • sh ℂ m, fun _ => emb 0 1, ?_, hz⟩
  refine IsLevel.of_span hd ?_ (lt_of_le_of_lt hz hh1) ?_ fun x _ => ?_
  · refine ContinuousLinearMap.ext fun x => Cop.ext fun j => ?_
    rw [_root_.smul_pow, smul_apply]
    change (h : ℂ) ^ (m + 1) • (sh ℂ m ^ (m + 1)) x j = 0
    rw [shift_pow m _ x j j.2, smul_zero]
  · have h1 : Module.finrank ℂ (Cop ℂ m) = (m + 1) * 1 := by
      have h2 := finrank_piLp (Fin (m + 1)) ℂ
      rw [Fintype.card_fin, Module.finrank_self] at h2
      exact h2
    rw [h1, Fintype.card_unit]
    ring
  · have h1 : x = ∑ l : Fin (m + 1), (x l * ((h : ℂ) ^ (l : ℕ))⁻¹) •
        ((((h : ℂ) • sh ℂ m) ^ (l : ℕ)) (emb 0 1)) := by
      have h2 : ∀ l : Fin (m + 1), (x l * ((h : ℂ) ^ (l : ℕ))⁻¹) • ((((h : ℂ) • sh ℂ m) ^ (l : ℕ)) (emb 0 1)) =
          (emb l (x l) : Cop ℂ m) := fun l => by
        rw [_root_.smul_pow, smul_apply, shift_emb m l l.2, smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hhc),
          mul_one]
        refine Cop.ext fun j => ?_
        change x l • (emb l (1 : ℂ) : Cop ℂ m) j = _
        by_cases hj : j = l
        · rw [hj, emb_self, emb_self, smul_eq_mul, mul_one]
        · rw [emb_ne hj, emb_ne hj, smul_zero]
      rw [Finset.sum_congr rfl fun l _ => h2 l]
      refine Cop.ext fun j => ?_
      have h3 := piLp_sum_apply (F := ℂ) Finset.univ (fun l => (emb l (x l) : Cop ℂ m)) j
      refine Eq.trans ?_ h3.symm
      rw [Finset.sum_eq_single j]
      · exact (emb_self j (x j)).symm
      · exact fun l _ hl => emb_ne (fun h => hl h.symm) _
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [h1]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨((), l), rfl⟩)

end Module

section Coeff

variable {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : I → E} {d : ℕ} (h : IsLevel S v d)

/-- **The coefficients.** -/
theorem exists_coeff : ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ G ∈ h.WW 2, ∃ g : I → ℂ[X], (∀ p, X ^ 2 ∣ g p) ∧
    (∀ p, wt (g p) ≤ d * (d * c₀)) ∧ G = ∑ p, aeval S (g p) * h.pr p ∧
      ∀ {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] {z : D →L[ℂ] D} {t : ℝ}, 0 ≤ t → t ≤ 1 → ‖z‖ ≤ t →
        ∀ p, ‖aeval z (g p)‖ ≤ d * c₀ * t := by
  obtain ⟨c₀, hc₀, h1⟩ := h.exists_coeff_bound 2
  refine ⟨c₀, hc₀, fun G hG => ?_⟩
  obtain ⟨t, ht1, ht2, ht3⟩ := h1 G hG
  refine ⟨fun p => ∑ l ∈ Finset.range d, t p l • X ^ l, fun p => ?_, fun p => ?_, ?_, ?_⟩
  · refine Finset.dvd_sum fun l _ => ?_
    rcases Nat.lt_or_ge l 2 with hl | hl
    · rw [ht2 p l hl, zero_smul]
      exact dvd_zero _
    · rw [smul_eq_C_mul]
      exact (pow_dvd_pow X hl).mul_left _
  · have h3 : ∀ l ∈ Finset.range d, wt (t p l • X ^ l : ℂ[X]) ≤ d * c₀ := fun l hl => by
      rw [wt_smul]
      have h2 : wt (X ^ l : ℂ[X]) = l := by
        rw [wt_eq (N := l + 1) (by rw [natDegree_X_pow]; omega), Finset.sum_eq_single l]
        · rw [coeff_X_pow_self, norm_one, mul_one]
        · intro k _ hk
          rw [coeff_X_pow, ite_eq_right hk, norm_zero, mul_zero]
        · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self l)) h
      rw [h2, mul_comm]
      have h3 : (l : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.1 hl).le
      exact mul_le_mul h3 (ht1 p l) (norm_nonneg _) (Nat.cast_nonneg _)
    refine (wt_sum_le _ _).trans ((Finset.sum_le_sum h3).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rw [ht3]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_pow, aeval_X, smul_mul_assoc]
  · intro D _ _ z s hs hs1 hz p
    rw [map_sum]
    have h2 : ∀ l ∈ Finset.range d, ‖aeval z (t p l • X ^ l : ℂ[X])‖ ≤ c₀ * s := fun l _ => by
      rw [map_smul, map_pow, aeval_X, norm_smul]
      rcases Nat.lt_or_ge l 2 with hl | hl
      · rw [ht2 p l hl, norm_zero, zero_mul]
        positivity
      · refine mul_le_mul (ht1 p l) ?_ (norm_nonneg _) hc₀
        obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
        refine (norm_pow_le' z (Nat.succ_pos k)).trans ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans ?_)
        rw [pow_succ]
        exact mul_le_of_le_one_left hs (pow_le_one₀ hs hs1)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h2).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

end Coeff

section Act

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ}
  {h : IsLevel S v d} {z : D →L[ℂ] D} {φ : A → P' →o P} {s : Bool} {ϱ : ℝ}

/-- The action of polynomials on the copies of an array. -/
theorem act_near (a : Arr h z φ s ϱ) (g : A × Om P → ℂ[X]) {c : ℝ} (hc : 0 ≤ c) (hg : ∀ τ, ‖aeval z (g τ)‖ ≤ c)
    (x : PiLp 2 fun _ : a.K => D) : ‖a.Φ (bd (fun k => aeval z (g (a.ty k))) x) -
      yG (fun α => ∑ p, aeval S (g (α, p)) * h.pr p) (a.Φ x)‖ ≤ c * ‖a.Φ x‖ := by
  set y := a.Φ x with hy
  set y' := a.Φ (bd (fun k => aeval z (g (a.ty k))) x) with hy'
  have h1 : y'.fst = (yG (fun α => ∑ p, aeval S (g (α, p)) * h.pr p) y).fst := piLp_ext fun α => by
    refine (a.act_fst g x α).trans ?_
    change _ = (∑ p, aeval S (g (α, p)) * h.pr p) (y.fst α)
    rw [sum_apply]
    rfl
  have h2 : ∀ k, y'.snd k = aeval z (g (a.ty₀ k)) (y.snd k) := fun k => a.act_snd g x k
  have h3 : ‖y' - yG (fun α => ∑ p, aeval S (g (α, p)) * h.pr p) y‖ ^ 2 = ‖y'.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have h4 : (y' - yG (fun α => ∑ p, aeval S (g (α, p)) * h.pr p) y).fst = 0 := sub_eq_zero.2 h1
    have h5 : (y' - yG (fun α => ∑ p, aeval S (g (α, p)) * h.pr p) y).snd = y'.snd := sub_zero _
    rw [h4, h5, norm_zero, zero_pow two_ne_zero, zero_add]
  have h4 : ‖y'.snd‖ ≤ c * ‖y.snd‖ := norm_le_of_apply hc fun k => by
    rw [h2]
    exact ((aeval z (g (a.ty₀ k))).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hg _) (norm_nonneg _))
  have h5 : ‖y.snd‖ ≤ ‖y‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2 y]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3]
  exact h4.trans (mul_le_mul_of_nonneg_left h5 hc)

end Act

end FinInv.CompLat
