import FinInv.CompLatNComm

/-!
# Part (e)

The notation is that of `FinInv/CompLatNSpace.lean` and `FinInv/CompLatNComm.lean`.

`comm_e`: this is part (e) of Proposition 4.6 of T. S. Tomar, "Compact lattices of invariant subspaces", version 3, for
the level `(W ⊕ W ⊕ E, S')`. Let `D` be an operator of norm at most `1` that commutes with `S'` and with all elements of
`𝒥(E')₁`. It acts on `E` as `∑_{q, l < d} c_{q,l} S^l pr_q`. Let `b₀`, `b₁` be the numbers `c_{p,0}`, `c_{p,1}` for one
block `p`, let `g_q = ∑_{2 ≤ l < d} c_{q,l} z^l` and `D' = b₀ + b₁ S' + ∑_q g_q(S') pr'_q`.

* On `E` the operators `D` and `D'` are close, because `c_{q,0}` and `c_{q,1}` hardly depend on `q`.
* On `W ⊕ W` the operator `D'` acts as `H_p (α, β) = (c_{p,0} α, t₁ c_{p,1} α + c_{p,0} β)`, whose norm is at most `1`
  (`coeff_H`), up to a term with values in `E` that contains the small operator `T`. So the norm of `D'` is at most
  `1 + ε`.

The errors are at most `K (t + t/t₁ + u + u/t₁)`, where `u` bounds the norm of `T`, and `K` depends on `E` only.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 ISP.Base41

section End

variable {I : Type} [Fintype I] [DecidableEq I] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : I → E} {t₁ t u : ℝ} {d : ℕ} (h : IsLevel S v d)

/-- The polynomial `∑_{l < m} c_{l+2} z^l`. -/
noncomputable def rp (m : ℕ) (c : ℕ → ℂ) : ℂ[X] := ∑ l ∈ Finset.range m, c (l + 2) • X ^ l

theorem rp_mul (m : ℕ) (c : ℕ → ℂ) : rp m c * X ^ 2 = ∑ l ∈ Finset.range m, c (l + 2) • X ^ (l + 2) := by
  rw [rp, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [smul_mul_assoc, ← pow_add]

theorem wt_X_pow (n : ℕ) : wt (X ^ n : ℂ[X]) = n := by
  rw [wt_eq (N := n + 1) (by rw [natDegree_X_pow]; omega), Finset.sum_eq_single n]
  · rw [coeff_X_pow_self, norm_one, mul_one]
  · intro k _ hk
    rw [coeff_X_pow, ite_eq_right hk, norm_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h

theorem wt_rp_le {m : ℕ} {c : ℕ → ℂ} {K : ℝ} (hc : ∀ l, ‖c l‖ ≤ K) : wt (rp m c * X ^ 2) ≤ m * (K * (m + 2)) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hc 0)
  rw [rp_mul]
  refine (wt_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => K * ((m : ℝ) + 2)) fun l hl => ?_).trans
    (le_of_eq ?_))
  · rw [wt_smul, wt_X_pow]
    have h1 : (((l + 2 : ℕ) : ℝ)) ≤ (m : ℝ) + 2 := by
      have h2 : ((l + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by have := Finset.mem_range.1 hl; omega)
      push_cast at h2 ⊢
      exact h2
    exact mul_le_mul (hc _) h1 (Nat.cast_nonneg _) hK
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The operator `∑_{l < m + 2} c_l S^l`, with the first two terms separated. -/
theorem sum_rp (m : ℕ) (c : ℕ → ℂ) (x : E) : ∑ l ∈ Finset.range (m + 2), c l • (S ^ l) x =
    aeval S (rp m c * X ^ 2) x + c 1 • S x + c 0 • x := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', rp_mul, map_sum, sum_apply, pow_zero, zero_add, pow_one]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, _root_.smul_apply, aeval_X_pow_apply]

variable (S t₁ t) in
/-- The operator `D' = b₀ + b₁ S' + ∑_q g_q(S') pr'_q`. -/
noncomputable def dd (h' : IsLevel (Sn S v t₁ t) (fun i => mk (bw t i) 0 0) (d + 2)) (b₀ b₁ : ℂ) (g : I → ℂ[X]) :
    NSp I E →L[ℂ] NSp I E := b₀ • 1 + b₁ • Sn S v t₁ t + ∑ q, aeval (Sn S v t₁ t) (g q) * h'.pr q

/-- The operator `b₀ + b₁ S + ∑_q g_q(S) pr_q` on `E`. -/
noncomputable def de (h : IsLevel S v d) (b₀ b₁ : ℂ) (g : I → ℂ[X]) : E →L[ℂ] E :=
  b₀ • 1 + b₁ • S + ∑ q, aeval S (g q) * h.pr q

theorem de_apply (b₀ b₁ : ℂ) (g : I → ℂ[X]) (x : E) :
    de h b₀ b₁ g x = b₀ • x + b₁ • S x + ∑ q, aeval S (g q) (h.pr q x) := by
  unfold de
  rw [_root_.add_apply, _root_.add_apply, sum_apply]
  rfl

variable (h' : IsLevel (Sn S v t₁ t) (fun i => mk (bw t i) 0 0) (d + 2)) (ht : 0 < t)
include h ht

theorem dd_apply (b₀ b₁ : ℂ) (r : I → ℂ[X]) (y : NSp I E) : dd S t₁ t h' b₀ b₁ (fun q => r q * X ^ 2) y =
    mk (b₀ • y.fst.fst) ((b₁ * (t₁ : ℂ)) • y.fst.fst + b₀ • y.fst.snd) (de h b₀ b₁ (fun q => r q * X ^ 2) y.snd) +
      en (b₁ • Tn v t y.fst.snd +
        ∑ q, aeval S (r q) (h.pr q ((t₁ : ℂ) • Tn v t y.fst.fst + S (Tn v t y.fst.snd)))) := by
  have h1 : dd S t₁ t h' b₀ b₁ (fun q => r q * X ^ 2) y = b₀ • y + b₁ • Sn S v t₁ t y +
      ∑ q, aeval (Sn S v t₁ t) (r q * X ^ 2) (h'.pr q y) := by
    unfold dd
    rw [_root_.add_apply, _root_.add_apply, sum_apply]
    rfl
  rw [h1, de_apply]
  simp only [aeval_Sn_pr h h' ht]
  rw [Finset.sum_add_distrib, ← map_sum, ← map_sum, en_apply, en_apply, en_apply]
  nth_rw 1 [← mk_eta y]
  nth_rw 4 [← mk_eta y]
  rw [Sn_mk, mk_smul, mk_smul, mk_add, mk_add, mk_add, mk_add, smul_zero, add_zero, add_zero, add_zero, add_zero,
    smul_smul, smul_add]
  exact congrArg₂ (mk (b₀ • y.fst.fst)) (by rw [add_zero, add_comm]) (by abel)

theorem dd_en (b₀ b₁ : ℂ) (r : I → ℂ[X]) (x : E) :
    dd S t₁ t h' b₀ b₁ (fun q => r q * X ^ 2) (en x) = en (de h b₀ b₁ (fun q => r q * X ^ 2) x) := by
  rw [dd_apply h h' ht, en_apply, en_apply, en_apply]
  change mk (b₀ • 0) ((b₁ * (t₁ : ℂ)) • 0 + b₀ • 0) _ +
    mk 0 0 (b₁ • Tn v t 0 + ∑ q, aeval S (r q) (h.pr q ((t₁ : ℂ) • Tn v t 0 + S (Tn v t 0)))) = _
  simp only [map_zero, smul_zero, add_zero, Finset.sum_const_zero]
  rw [mk_add, add_zero, add_zero]
  rfl

end End

section Estimate

variable {I : Type} [Fintype I] [DecidableEq I] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : I → E} {d : ℕ} (h : IsLevel S v d)
include h

/-- On `E` the operators are close. -/
theorem norm_sub_de_le {m : ℕ} (hdm : d = m + 2) {U : E →L[ℂ] E} {τ : I → ℕ → ℂ}
    (hτ : U = ∑ i, ∑ l ∈ Finset.range d, τ i l • (S ^ l * h.pr i)) {b₀ b₁ : ℂ} {a₀ a₁ : ℝ}
    (h0 : ∀ q, ‖τ q 0 - b₀‖ ≤ a₀) (h1 : ∀ q, ‖τ q 1 - b₁‖ ≤ a₁) (x : E) :
    ‖U x - de h b₀ b₁ (fun q => rp m (τ q) * X ^ 2) x‖ ≤ (∑ q, ‖h.pr q‖) * (a₀ + a₁) * ‖x‖ := by
  subst hdm
  have h2 : U x = ∑ q, (aeval S (rp m (τ q) * X ^ 2) (h.pr q x) + τ q 1 • S (h.pr q x) + τ q 0 • h.pr q x) := by
    rw [hτ, sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← sum_rp, sum_apply]
    rfl
  have h3 : de h b₀ b₁ (fun q => rp m (τ q) * X ^ 2) x =
      ∑ q, (aeval S (rp m (τ q) * X ^ 2) (h.pr q x) + b₁ • S (h.pr q x) + b₀ • h.pr q x) := by
    rw [de_apply, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← map_sum,
      h.sum_pr_apply]
    abel
  rw [h2, h3, ← Finset.sum_sub_distrib]
  have h4 : ∀ q ∈ Finset.univ, ‖(aeval S (rp m (τ q) * X ^ 2) (h.pr q x) + τ q 1 • S (h.pr q x) + τ q 0 • h.pr q x) -
      (aeval S (rp m (τ q) * X ^ 2) (h.pr q x) + b₁ • S (h.pr q x) + b₀ • h.pr q x)‖ ≤
        ‖h.pr q‖ * ((a₀ + a₁) * ‖x‖) := fun q _ => by
    generalize aeval S (rp m (τ q) * X ^ 2) (h.pr q x) = z
    obtain ⟨y, hy⟩ : ∃ y, y = h.pr q x := ⟨_, rfl⟩
    have hy1 : ‖y‖ ≤ ‖h.pr q‖ * ‖x‖ := hy ▸ (h.pr q).le_opNorm x
    have hSy : ‖S y‖ ≤ ‖y‖ := by
      have := S.le_of_opNorm_le h.norm.le y
      rwa [one_mul] at this
    have ha₁ : 0 ≤ a₁ := (norm_nonneg _).trans (h1 q)
    have ha₀ : 0 ≤ a₀ := (norm_nonneg _).trans (h0 q)
    rw [← hy]
    have h5 : z + τ q 1 • S y + τ q 0 • y - (z + b₁ • S y + b₀ • y) = (τ q 1 - b₁) • S y + (τ q 0 - b₀) • y := by
      rw [sub_smul, sub_smul]
      abel
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    have h6 := mul_le_mul (h1 q) hSy (norm_nonneg _) ha₁
    have h7 := mul_le_mul_of_nonneg_right (h0 q) (norm_nonneg y)
    have h8 := mul_le_mul_of_nonneg_left hy1 (add_nonneg ha₀ ha₁)
    linarith
  refine (norm_sum_le_of_le _ h4).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, mul_assoc]

omit h in
theorem norm_sq_two {b₀ b₁ : ℂ} (hH : ∀ α β : ℂ, ‖b₀ * α‖ ^ 2 + ‖b₁ * α + b₀ * β‖ ^ 2 ≤ ‖α‖ ^ 2 + ‖β‖ ^ 2)
    (a b : NW I) : ‖b₀ • a‖ ^ 2 + ‖b₁ • a + b₀ • b‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => hH (a j) (b j)

omit h in
/-- The numbers in part (e). -/
theorem numbers_e {t t₁ u C K₅ : ℝ} (ht : 0 < t) (ht₁ : 0 < t₁) (hu : 0 ≤ u) (hC : 0 ≤ C) (hK : 0 ≤ K₅) :
    C * (3 * t + 3 * t / t₁) + (u / t₁ + C * K₅ * (2 * u)) ≤
      (3 * C + 1 + 2 * (C * K₅)) * (t + t / t₁ + u + u / t₁) := by
  have h1 : 0 ≤ t / t₁ := by positivity
  have h2 : 0 ≤ u / t₁ := by positivity
  have h3 : 3 * t / t₁ = 3 * (t / t₁) := by ring
  have h4 : 0 ≤ C * K₅ := mul_nonneg hC hK
  rw [h3]
  nlinarith [mul_nonneg hC h1, mul_nonneg hC h2, mul_nonneg hC ht.le, mul_nonneg hC hu, mul_nonneg h4 h1,
    mul_nonneg h4 h2, mul_nonneg h4 ht.le, mul_nonneg h4 hu]

/-- **Part (e).** -/
theorem comm_e [Nonempty I] (hd : 2 ≤ d) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {t₁ t u : ℝ}
    (h' : IsLevel (Sn S v t₁ t) (fun i => mk (bw t i) 0 0) (d + 2)), 0 < t₁ → t₁ ≤ 1 → 0 < t → ‖Tn v t‖ ≤ u →
    ∀ {ε : ℝ}, K * (t + t / t₁ + u + u / t₁) ≤ ε → ∀ D : NSp I E →L[ℂ] NSp I E, ‖D‖ ≤ 1 →
      D * Sn S v t₁ t = Sn S v t₁ t * D → (∀ G ∈ h'.WW 2, D * G = G * D) →
      ∃ (b₀ b₁ : ℂ) (g : I → ℂ[X]), (∀ q, X ^ 2 ∣ g q) ∧ ‖dd S t₁ t h' b₀ b₁ g‖ ≤ 1 + ε ∧
        ∀ x : E, ‖D (en x) - dd S t₁ t h' b₀ b₁ g (en x)‖ ≤ ε * ‖x‖ := by
  obtain ⟨m, hdm⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨c, hc, hcoeff⟩ := h.exists_coeff_bound 0
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ q, ‖h.pr q‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨K₅, hK₅⟩ : ∃ K₅ : ℝ, K₅ = m * (c * (m + 2)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K₅ := by
    rw [hK₅]
    positivity
  refine ⟨3 * C + 1 + 2 * (C * K₅), by positivity, ?_⟩
  intro t₁ t u h' ht₁ ht₁' ht hT ε hε D hD hDS hDJ
  have hu : 0 ≤ u := (norm_nonneg _).trans hT
  obtain ⟨U, hUW, hU⟩ := exists_restr h h' ht₁.ne' ht hDS hDJ hD
  obtain ⟨τ, hτc, -, hτ⟩ := hcoeff U hUW
  obtain ⟨p⟩ := ‹Nonempty I›
  obtain ⟨e₁, he₁⟩ : ∃ e₁, e₁ = C * (3 * t + 3 * t / t₁) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂, e₂ = u / t₁ + C * K₅ * (2 * u) := ⟨_, rfl⟩
  have he₁0 : 0 ≤ e₁ := by
    rw [he₁]
    positivity
  have he₂0 : 0 ≤ e₂ := by
    rw [he₂]
    positivity
  have hsum : e₁ + e₂ ≤ ε := by
    rw [he₁, he₂]
    exact (numbers_e ht ht₁ hu hC0 hK0).trans hε
  have hn₁ : ‖(t₁ : ℂ)‖ = t₁ := by rw [Complex.norm_real, Real.norm_of_nonneg ht₁.le]
  have h1 : ∀ x, ‖U x - de h (τ p 0) (τ p 1) (fun q => rp m (τ q) * X ^ 2) x‖ ≤ e₁ * ‖x‖ := fun x => by
    rw [he₁, hC]
    refine norm_sub_de_le h hdm hτ (fun q => (coeff_sub_le h h' ht₁.ne' ht hDS hU hτ hD hd q p).1) (fun q => ?_) x
    have h2 := (coeff_sub_le h h' ht₁.ne' ht hDS hU hτ hD hd q p).2
    rw [← mul_sub, norm_mul, hn₁] at h2
    rw [le_div_iff₀ ht₁]
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = de h (τ p 0) (τ p 1) (fun q => rp m (τ q) * X ^ 2) := ⟨_, rfl⟩
  refine ⟨τ p 0, τ p 1, fun q => rp m (τ q) * X ^ 2, fun q => dvd_mul_left _ _, ?_, fun x => ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun y => ?_
    rw [dd_apply h h' ht, ← hB]
    rw [← hB] at h1
    obtain ⟨n1, n2, n3⟩ := norm_parts_le y
    -- the part in `E` that contains `T`
    have h2 : ‖τ p 1 • Tn v t y.fst.snd + ∑ q, aeval S (rp m (τ q)) (h.pr q ((t₁ : ℂ) • Tn v t y.fst.fst +
        S (Tn v t y.fst.snd)))‖ ≤ e₂ * ‖y‖ := by
      have h3 : ‖τ p 1‖ ≤ 1 / t₁ := by
        have h4 := (coeff_le h h' ht₁.ne' ht hDS hU hτ hD hd p).2
        rw [norm_mul, hn₁] at h4
        rw [le_div_iff₀ ht₁]
        linarith
      have h4 : ‖τ p 1 • Tn v t y.fst.snd‖ ≤ u / t₁ * ‖y‖ := by
        rw [norm_smul]
        have h5 := ((Tn v t).le_of_opNorm_le hT y.fst.snd).trans (mul_le_mul_of_nonneg_left n2 hu)
        refine (mul_le_mul h3 h5 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
        ring
      have h5 := norm_tail_le h.norm.le ht₁.le ht₁' hT y
      generalize (t₁ : ℂ) • Tn v t y.fst.fst + S (Tn v t y.fst.snd) = w at h5 ⊢
      have h6 : ∀ q ∈ Finset.univ, ‖aeval S (rp m (τ q)) (h.pr q w)‖ ≤ ‖h.pr q‖ * (K₅ * (2 * u * ‖y‖)) :=
        fun q _ => by
          have h7 : ‖aeval S (rp m (τ q))‖ ≤ K₅ :=
            (norm_aeval_le_wt h.norm.le _).trans (hK₅ ▸ wt_rp_le fun l => hτc q l)
          have h8 := ((h.pr q).le_opNorm w).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
          refine ((aeval S (rp m (τ q))).le_of_opNorm_le h7 _).trans
            ((mul_le_mul_of_nonneg_left h8 hK0).trans (le_of_eq ?_))
          ring
      have h7 := norm_sum_le_of_le _ h6
      rw [← Finset.sum_mul, ← hC] at h7
      refine (norm_add_le _ _).trans ((add_le_add h4 h7).trans (le_of_eq ?_))
      rw [he₂]
      ring
    -- the other part
    have h3 : ‖mk (τ p 0 • y.fst.fst) ((τ p 1 * (t₁ : ℂ)) • y.fst.fst + τ p 0 • y.fst.snd) (B y.snd)‖ ≤
        (1 + e₁) * ‖y‖ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      have h4 := norm_sq_mk y.fst.fst y.fst.snd y.snd
      rw [mk_eta] at h4
      have h5 := norm_sq_two (I := I) (b₀ := τ p 0) (b₁ := τ p 1 * (t₁ : ℂ)) (fun α β => by
        rw [mul_comm (τ p 1)]
        exact coeff_H h h' ht₁.ne' ht hDS hU hτ hD hd p α β) y.fst.fst y.fst.snd
      have h6 : ‖B y.snd‖ ≤ (1 + e₁) * ‖y.snd‖ := by
        have h7 := norm_le_norm_add_norm_sub (U y.snd) (B y.snd)
        have h8 := U.le_of_opNorm_le hUW.1 y.snd
        have h9 := h1 y.snd
        linarith
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
      have h8 : 1 ≤ (1 + e₁) ^ 2 := one_le_pow₀ (by linarith)
      have h9 := mul_le_mul_of_nonneg_right h8 (add_nonneg (sq_nonneg ‖y.fst.fst‖) (sq_nonneg ‖y.fst.snd‖))
      rw [mul_pow] at h7
      rw [norm_sq_mk, mul_pow, h4]
      linarith
    refine (norm_add_le _ _).trans ?_
    rw [(en (I := I) (E := E)).norm_map]
    have h4 := mul_le_mul_of_nonneg_right hsum (norm_nonneg y)
    linarith
  · rw [hU, dd_en h h' ht, ← map_sub, (en (I := I) (E := E)).norm_map]
    exact (h1 x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))

end Estimate

end FinInv.CompLat
