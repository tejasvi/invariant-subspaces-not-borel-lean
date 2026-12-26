import FinInv.Q81Join

/-!
# The joining lemma with polynomials of higher order

`h` is a level on `E` with the index set `I` and blocks of dimension `d`, and `B = 2 |I|`.

* `exists_lift_high`: the statement and the proof of `ISP.Base41.exists_lift_W` (`ISP/Base41G.lean`), with additional
  conclusions for the operator `W` on `n + 2` copies. The polynomials are divisible by `z^{B + d - 1}`, because in the
  sum `∑_r α_r ς^{-r} z^{l + (d - 1) r}` the coefficient `α_0` is `0` (`dvd_qpoly_high`). One has `2 d ≤ n + 2`,
  `W^{d²} (0, …, 0, x) = 0`, and `W^{d²} ξ = 0` implies `ξ_0 = 0`.
* `joining_high`: the joining lemma for levels `S'` with their own index set `I'`. For every `B' ≤ B + d - 1` the
  polynomials can be taken divisible by `z^{B'}`. So `2 |I'|` can be larger than `2 |I|`. The proof is that of
  `Q81.joining_small` (`FinInv/Q81Join.lean`).

These are Proposition 3.4 and Lemma 3.3 of T. S. Tomar, "Continuous lattices of invariant subspaces", version 2. The
paper attributes them to H. Liu and Q. Guo, for a fixed index set and without the condition on `Σ`, apart from the
statement that `W^{d²} ξ = 0` implies `ξ_0 = 0`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.ContLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP.Base41

section Lift

variable {I : Type} [Fintype I] [DecidableEq I]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {S : E →L[ℂ] E} {v : I → E} {d : ℕ}

/-- `S^m ξ = 0` implies `ξ = S^{d - m} η`. -/
theorem exists_of_pow_eq_zero (h : IsLevel S v d) {m : ℕ} (hm : m ≤ d) {ξ : E} (hξ : (S ^ m) ξ = 0) :
    ∃ η, ξ = (S ^ (d - m)) η := by
  have key : ∀ i, ∃ η, h.pr i ξ = (S ^ (d - m)) η := fun i => by
    obtain ⟨p, hp⟩ := h.exists_aeval i ξ
    have h1 : aeval S (X ^ m * p) (v i) = 0 := by
      rw [aeval_mul_apply, aeval_X_pow_apply, hp]
      have h2 := DFunLike.congr_fun ((h.pr_comm i).pow_left m).eq ξ
      change (S ^ m) (h.pr i ξ) = h.pr i ((S ^ m) ξ) at h2
      rw [h2, hξ, map_zero]
    have hb : (S ^ (d - 1)) (v i) ≠ 0 := h.li.ne_zero (i, ⟨d - 1, by have := h.pos; omega⟩)
    have h3 : X ^ m * X ^ (d - m) ∣ X ^ m * p := by
      rw [← pow_add, Nat.add_sub_cancel' hm]
      exact X_pow_dvd_of_aeval h.pow hb h1
    obtain ⟨p', rfl⟩ := (mul_dvd_mul_iff_left (pow_ne_zero m X_ne_zero)).1 h3
    exact ⟨aeval S p' (v i), by rw [← hp, aeval_mul_apply, aeval_X_pow_apply]⟩
  choose η hη using key
  refine ⟨∑ i, η i, ?_⟩
  rw [map_sum, ← h.sum_pr_apply ξ]
  exact Finset.sum_congr rfl fun i _ => hη i

variable (h : IsLevel S v d) (τ : ℝ) (a : I → ℕ → ℂ) {m : ℕ}

theorem entry_pow_eq_zero (c : I → ℂ) {k : ℕ} (hk : d ≤ k) : (∑ i, c i • (S * h.pr i)) ^ k = 0 := by
  rw [entry_pow]
  exact Finset.sum_eq_zero fun i _ => by rw [pow_eq_zero_of_ge h.pow hk, zero_mul, smul_zero]

/-- The first component of `Y^k z` is `0` for `k ≥ d`. -/
theorem yg_pow_first {k : ℕ} (hk : d ≤ k) (z : Cop E m) : (yg h τ a m ^ k) z 0 = 0 := by
  have key : ∀ k : ℕ, (yg h τ a m ^ k) z 0 = ((∑ i, a i 0 • (S * h.pr i)) ^ k) (z 0) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ_apply, pow_succ_apply, ← ih]
      change (∑ i, a i 0 • (S * h.pr i)) (((yg h τ a m ^ k) z) 0) + (τ : ℂ) • sh E m ((yg h τ a m ^ k) z) 0 = _
      rw [sh_zero, smul_zero, add_zero]
  rw [key, entry_pow_eq_zero h _ hk]
  rfl

/-- `Y^k (0, …, 0, x) = 0` for `k ≥ d`. -/
theorem yg_pow_last {k : ℕ} (hk : d ≤ k) (x : E) : (yg h τ a m ^ k) (emb (Fin.last m) x) = 0 := by
  have key : ∀ k : ℕ, (yg h τ a m ^ k) (emb (Fin.last m) x) =
      emb (Fin.last m) (((∑ i, a i m • (S * h.pr i)) ^ k) x) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ_apply, pow_succ_apply, ih]
      generalize ((∑ i, a i m • (S * h.pr i)) ^ k) x = y
      refine Cop.ext fun j => ?_
      change (∑ i, a i j • (S * h.pr i)) (emb (Fin.last m) y j) + (τ : ℂ) • sh E m (emb (Fin.last m) y) j = _
      have h1 : sh E m (emb (Fin.last m) y) j = 0 := by
        refine Fin.cases (sh_zero _) (fun i => ?_) j
        rw [sh_succ, emb_ne (Fin.castSucc_lt_last i).ne]
      rw [h1, smul_zero, add_zero]
      by_cases hj : j = Fin.last m
      · rw [hj, emb_self, emb_self, Fin.val_last]
      · rw [emb_ne hj, emb_ne hj, map_zero]
  rw [key, entry_pow_eq_zero h _ hk]
  refine Cop.ext fun j => ?_
  by_cases hj : j = Fin.last m
  · rw [hj, emb_self]
    rfl
  · rw [emb_ne hj]
    rfl

theorem dvd_qpoly_high {Q : ℂ[X]} (hQ : Q.coeff 0 = 0) {B l : ℕ} (d : ℕ) (ς : ℂ) (hl : B ≤ l) :
    X ^ (B + (d - 1)) ∣ qpoly Q B d ς l := by
  refine Finset.dvd_sum fun r _ => ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [hQ, zero_mul, zero_smul]
    exact dvd_zero _
  · rw [smul_eq_C_mul]
    refine (pow_dvd_pow X ?_).mul_left _
    have := Nat.le_mul_of_pos_right (d - 1) hr
    omega

/-- **The lift** with polynomials divisible by `z^{B + d - 1}`. -/
theorem exists_lift_high [Nonempty I] (h : IsLevel S v d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (n : ℕ) (W : Cop E (n + 1) →L[ℂ] Cop E (n + 1))
      (hW : IsLevel W (fun i => (emb 0 (v i) : Cop E (n + 1))) ((n + 2) * d)),
      (∀ i, hW.pr i = pg h (n + 1) i) ∧
      (∀ (i : I) (ξ : Cop E (n + 1)) (g : E), pg h (n + 1) i ξ = ξ → ξ 0 ≠ 0 → h.pr i g = g →
        ∃ q : ℂ[X], X ^ Fintype.card (I × Bool) ∣ q ∧ aeval W q ξ = emb (Fin.last (n + 1)) g) ∧
      2 * d ≤ n + 2 ∧ Fintype.card (I × Bool) + (d - 1) ≤ (n + 2) * d ∧
      (∀ x : E, (W ^ (d ^ 2)) (emb (Fin.last (n + 1)) x) = 0) ∧
      (∀ ξ : Cop E (n + 1), (W ^ (d ^ 2)) ξ = 0 → ξ 0 = 0) ∧
      ‖W - xop S (n + 1)‖ ≤ δ / 8 ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ U ∈ h.WW (Fintype.card (I × Bool)), ∀ U' ∈ h.WW (Fintype.card (I × Bool)), ∃ q : ℂ[X],
        X ^ (Fintype.card (I × Bool) + (d - 1)) ∣ q ∧ wt q ≤ C ∧ ‖aeval W q - dl (n + 1) U U'‖ ≤ δ / 8 := by
  have hd := h.pos
  -- the numbers `u_h` and the interpolation polynomials
  let eK := Fintype.equivFin (I × Bool)
  let u : I × Bool → ℂ := fun k => (((eK k : ℕ) + 1 : ℕ) : ℂ)⁻¹
  have hu0 : ∀ k, u k ≠ 0 := fun k => inv_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
  have hu : Function.Injective u := fun k k' hk => by
    have h1 : (((eK k : ℕ) + 1 : ℕ) : ℂ) = (((eK k' : ℕ) + 1 : ℕ) : ℂ) := inv_injective hk
    have h2 : (eK k : ℕ) = eK k' := by exact_mod_cast Nat.succ_injective (Nat.cast_injective h1)
    exact eK.injective (Fin.ext h2)
  have hu1 : ∀ k, ‖u k‖ ≤ 1 := fun k => by
    rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos _)
  obtain ⟨L, hL⟩ := exists_interp u hu hu0
  set B := Fintype.card (I × Bool) with hBdef
  obtain ⟨c, hc0, hc⟩ := h.exists_coeff_bound B
  -- the constants
  set κ := ∑ i, ‖S * h.pr i‖ with hκ
  have hκ0 : 0 ≤ κ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let M : I × Bool → ℕ → ℝ := fun k l => ∑ r ∈ Finset.range (B + 1), ‖(L k).coeff r‖ * ((κ + 2) ^ B * (l + B))
  have hM0 : ∀ k l, 0 ≤ M k l := fun k l => Finset.sum_nonneg fun _ _ => by positivity
  set MM := ∑ i : I, ∑ l ∈ Finset.range d, (c * M (i, false) l + c * M (i, true) l) with hMM
  have hMM0 : 0 ≤ MM := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
    add_nonneg (mul_nonneg hc0 (hM0 _ _)) (mul_nonneg hc0 (hM0 _ _))
  set e := δ / (8 * (MM + 1)) with he
  have he0 : 0 < e := by positivity
  have heM : MM * e ≤ δ / 8 := by
    rw [he, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have he8 : e ≤ δ / 8 := by
    rw [he, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set τ := e / (κ + 1) with hτdef
  have hτ : 0 < τ := by positivity
  have hτκ : τ * κ + τ = e := by
    rw [hτdef]
    field_simp
  have hτ1 : τ ≤ 1 := by nlinarith [mul_nonneg hτ.le hκ0]
  -- the numbers `a^{(i)}_j`
  choose n₀ hn₀ using fun i => exists_cancel hτ (u (i, false)) (u (i, true)) d
  set n := (∑ i, n₀ i) + (2 * d ^ 2 + B) with hn
  have hn1 : ∀ i, n ≥ n₀ i := fun i =>
    (Finset.single_le_sum (f := n₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_right _ _)
  choose a ha0 ham haτ hprod using fun i => hn₀ i n (hn1 i)
  have ha1 : ∀ i, ∀ j ≤ n + 1, ‖a i j‖ ≤ 1 := fun i j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [ha0]; exact hu1 _
    · rcases Nat.eq_or_lt_of_le hj with rfl | hj1
      · rw [ham]; exact hu1 _
      · exact (haτ i j hj0 (by omega)).trans hτ1
  have hY : yg h τ a (n + 1) ^ (n + 1 + 1) = 0 := yg_pow h τ a hprod
  -- `ς` and `W`
  set e₁ := min e ((1 - ‖S‖) / 2) with he₁
  have hS1 := h.norm
  have he₁0 : 0 < e₁ := lt_min he0 (by linarith)
  set G := gg h a hτ.ne' (n + 1) with hG
  set ς : ℝ := e₁ / (‖G‖ + 1) with hς
  have hς0 : 0 < ς := by positivity
  have hςc : (ς : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hς0.ne'
  set W := wg h a hτ.ne' (n + 1) (ς : ℂ) with hWdef
  have hWX : ‖W - xop S (n + 1)‖ ≤ e₁ := by
    rw [hWdef, wg, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg hς0.le, ← hG, hς,
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg G]
  have hX : ‖xop S (n + 1)‖ ≤ ‖S‖ := norm_dg_le (norm_nonneg _) fun _ => le_rfl
  have hW1 : ‖W‖ < 1 := by
    have h1 : ‖W‖ ≤ ‖W - xop S (n + 1)‖ + ‖xop S (n + 1)‖ := by
      simpa using norm_add_le (W - xop S (n + 1)) (xop S (n + 1))
    have h2 := min_le_right e ((1 - ‖S‖) / 2)
    linarith
  have hL' := isLevel_wg h a hτ.ne' hY hςc hW1
  have hWd := wg_pow h a hτ.ne' hY (ς : ℂ)
  have hBn : 2 * d ^ 2 + B ≤ (n + 1 + 1) * d := by
    have h1 : 2 * d ^ 2 + B ≤ n := Nat.le_add_left _ _
    nlinarith
  have hn2 : 2 * d ≤ n + 2 := by nlinarith
  have hW2 : W ^ (d ^ 2) = (ς : ℂ) ^ d • yg h τ a (n + 1) ^ d := by rw [pow_two, pow_mul, hWd, _root_.smul_pow]
  refine ⟨n, W, hL', pr_wg h a hτ.ne' hY hL', fun i ξ g h1 h2 h3 =>
    exists_transfer h a hτ.ne' hY hL' hBn h1 h2 h3, hn2, ?_, fun x => ?_, fun ξ hξ => ?_,
    (hWX.trans (min_le_left _ _)).trans he8, ?_⟩
  · have h1 : n + 2 ≤ (n + 2) * d := Nat.le_mul_of_pos_right _ hd
    have h2 : d ≤ d ^ 2 := by nlinarith
    omega
  · rw [hW2, smul_apply, yg_pow_last h τ a le_rfl, smul_zero]
  · obtain ⟨η, rfl⟩ := exists_of_pow_eq_zero hL' (show d ^ 2 ≤ (n + 1 + 1) * d by omega) hξ
    have h1 : (n + 1 + 1) * d - d ^ 2 = d * (n + 2 - d) := by rw [pow_two, ← Nat.sub_mul, mul_comm]
    rw [h1, pow_mul, hWd, _root_.smul_pow, smul_apply]
    change (ς : ℂ) ^ (n + 2 - d) • (yg h τ a (n + 1) ^ (n + 2 - d)) η 0 = 0
    rw [yg_pow_first h τ a (by omega), smul_zero]
  -- the polynomials
  let Q : I × Bool → ℕ → ℂ[X] := fun k l => qpoly (L k) B d (ς : ℂ) l
  have hest : ∀ (k : I × Bool) (l : ℕ), B ≤ l → ‖aeval W (Q k l) -
      dl (n + 1) (∑ i, (L k).eval (a i 0) • (S ^ l * h.pr i)) (∑ i, (L k).eval (a i (n + 1)) • (S ^ l * h.pr i))‖ ≤
        M k l * e := fun k l hl =>
    norm_qpoly_sub_le h hd hςc hWd (hL k).1 (hL k).2.1 hl (by linarith) hW1.le (hX.trans hS1.le)
      ((norm_yg_le h hτ.le ha1).trans (by linarith)) ((norm_zg_le h ha1).trans (by linarith))
      (hWX.trans (min_le_left _ _))
      ((norm_yg_sub_zg_le h hτ.le fun i j h1 h2 => haτ i j h1 (by omega)).trans hτκ.le)
  have hfirst : ∀ (i : I) (l : ℕ) (b : Bool), ∑ k, (L (i, b)).eval (a k 0) • (S ^ l * h.pr k) =
      if b = false then S ^ l * h.pr i else 0 := fun i l b => by
    have h1 : ∀ k, (L (i, b)).eval (a k 0) = if k = i ∧ b = false then 1 else 0 := fun k => by
      rw [ha0, (hL (i, b)).2.2 (k, false)]
      simp [Prod.ext_iff, eq_comm]
    simp only [h1]
    cases b
    · simp
    · simp
  have hlast : ∀ (i : I) (l : ℕ) (b : Bool), ∑ k, (L (i, b)).eval (a k (n + 1)) • (S ^ l * h.pr k) =
      if b = true then S ^ l * h.pr i else 0 := fun i l b => by
    have h1 : ∀ k, (L (i, b)).eval (a k (n + 1)) = if k = i ∧ b = true then 1 else 0 := fun k => by
      rw [ham, (hL (i, b)).2.2 (k, true)]
      simp [Prod.ext_iff, eq_comm]
    simp only [h1]
    cases b
    · simp
    · simp
  have hestf : ∀ (i : I) (l : ℕ), B ≤ l →
      ‖aeval W (Q (i, false) l) - dl (n + 1) (S ^ l * h.pr i) 0‖ ≤ M (i, false) l * e := fun i l hl => by
    have h1 := hest (i, false) l hl
    rwa [hfirst, hlast, ite_eq_left rfl, ite_eq_right (by decide)] at h1
  have hestt : ∀ (i : I) (l : ℕ), B ≤ l →
      ‖aeval W (Q (i, true) l) - dl (n + 1) 0 (S ^ l * h.pr i)‖ ≤ M (i, true) l * e := fun i l hl => by
    have h1 := hest (i, true) l hl
    rwa [hfirst, hlast, ite_eq_right (by decide), ite_eq_left rfl] at h1
  refine ⟨(∑ i : I, ∑ l ∈ Finset.range d, (c * wt (Q (i, false) l) + c * wt (Q (i, true) l))) + 1, ?_, ?_⟩
  · have : 0 ≤ ∑ i : I, ∑ l ∈ Finset.range d, (c * wt (Q (i, false) l) + c * wt (Q (i, true) l)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
        add_nonneg (mul_nonneg hc0 (wt_nonneg _)) (mul_nonneg hc0 (wt_nonneg _))
    linarith
  intro U hU U' hU'
  obtain ⟨t, ht1, ht2, rfl⟩ := hc U hU
  obtain ⟨t', ht1', ht2', rfl⟩ := hc U' hU'
  refine ⟨∑ i : I, ∑ l ∈ Finset.range d, (t i l • Q (i, false) l + t' i l • Q (i, true) l), ?_, ?_, ?_⟩
  · refine Finset.dvd_sum fun i _ => Finset.dvd_sum fun l _ => ?_
    rcases Nat.lt_or_ge l B with hl | hl
    · rw [ht2 i l hl, ht2' i l hl, zero_smul, zero_smul, add_zero]
      exact dvd_zero _
    · rw [smul_eq_C_mul, smul_eq_C_mul]
      exact dvd_add ((dvd_qpoly_high (hL _).2.1 d _ hl).mul_left _) ((dvd_qpoly_high (hL _).2.1 d _ hl).mul_left _)
  · refine le_trans ((wt_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (wt_sum_le _ _).trans
      (Finset.sum_le_sum fun l _ => ?_))) (le_add_of_nonneg_right zero_le_one)
    refine (wt_add_le _ _).trans ?_
    rw [wt_smul, wt_smul]
    exact add_le_add (mul_le_mul_of_nonneg_right (ht1 i l) (wt_nonneg _))
      (mul_le_mul_of_nonneg_right (ht1' i l) (wt_nonneg _))
  · have e1 : dl (n + 1) (∑ i, ∑ l ∈ Finset.range d, t i l • (S ^ l * h.pr i))
        (∑ i, ∑ l ∈ Finset.range d, t' i l • (S ^ l * h.pr i)) =
        ∑ i, ∑ l ∈ Finset.range d,
          (t i l • dl (n + 1) (S ^ l * h.pr i) 0 + t' i l • dl (n + 1) 0 (S ^ l * h.pr i)) := by
      rw [dl_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dl_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← dl_smul, ← dl_smul, ← dl_add, smul_zero, smul_zero, add_zero, zero_add]
    rw [e1, map_sum, ← Finset.sum_sub_distrib]
    refine le_trans ?_ heM
    rw [hMM, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    have e2 : aeval W (t i l • Q (i, false) l + t' i l • Q (i, true) l) -
        (t i l • dl (n + 1) (S ^ l * h.pr i) 0 + t' i l • dl (n + 1) 0 (S ^ l * h.pr i)) =
        t i l • (aeval W (Q (i, false) l) - dl (n + 1) (S ^ l * h.pr i) 0) +
          t' i l • (aeval W (Q (i, true) l) - dl (n + 1) 0 (S ^ l * h.pr i)) := by
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
      abel
    rw [e2, add_mul, mul_assoc, mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      rcases Nat.lt_or_ge l B with hl | hl
      · rw [ht2 i l hl, norm_zero, zero_mul]
        exact mul_nonneg hc0 (mul_nonneg (hM0 _ _) he0.le)
      · exact mul_le_mul (ht1 i l) (hestf i l hl) (norm_nonneg _) hc0
    · rw [norm_smul]
      rcases Nat.lt_or_ge l B with hl | hl
      · rw [ht2' i l hl, norm_zero, zero_mul]
        exact mul_nonneg hc0 (mul_nonneg (hM0 _ _) he0.le)
      · exact mul_le_mul (ht1' i l) (hestt i l hl) (norm_nonneg _) hc0

/-- **The joining lemma** for levels with their own index sets. -/
theorem joining_high [Nonempty I] (h : IsLevel S v d) {Sig : Set ℂ} (hJ : SmallPoly Sig 0)
    (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) :
    ∃ (n : ℕ) (W : Cop E (n + 1) →L[ℂ] Cop E (n + 1))
      (hW : IsLevel W (fun i => (emb 0 (v i) : Cop E (n + 1))) ((n + 2) * d)),
      (∀ i, hW.pr i = pg h (n + 1) i) ∧
      (∀ (i : I) (ξ : Cop E (n + 1)) (g : E), pg h (n + 1) i ξ = ξ → ξ 0 ≠ 0 → h.pr i g = g →
        ∃ q : ℂ[X], X ^ Fintype.card (I × Bool) ∣ q ∧ aeval W q ξ = emb (Fin.last (n + 1)) g) ∧
      2 * d ≤ n + 2 ∧ (∀ x : E, (W ^ (d ^ 2)) (emb (Fin.last (n + 1)) x) = 0) ∧
      (∀ ξ : Cop E (n + 1), (W ^ (d ^ 2)) ξ = 0 → ξ 0 = 0) ∧
      ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {E' κ I' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'] [Fintype κ]
          [Fintype I'] [DecidableEq I'] (V : Cop E (n + 1) →ₗᵢ[ℂ] E') {r : κ → E'} {ν : κ → ℂ}, Orthonormal ℂ r →
          (∀ k, iadj V (r k) = 0) → (∀ k, ν k ∈ Sig) →
          ∀ {S' : E' →L[ℂ] E'} {v' : I' → E'} {d' : ℕ} (hS' : IsLevel S' v' d'),
          ‖S' - (cj V W + dgo r ν)‖ < θ → ‖S' - (gam V S + dgo r ν)‖ ≤ δ ∧
          ∀ B' ≤ Fintype.card (I × Bool) + (d - 1), ∀ U ∈ h.WW (Fintype.card (I × Bool)),
            ∀ U' ∈ h.WW (Fintype.card (I × Bool)), ∃ q : ℂ[X],
            X ^ B' ∣ q ∧ wt q ≤ C ∧ (∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) ∧
            aeval S' q ∈ hS'.WW B' ∧ ‖aeval S' q - cj V (dl (n + 1) U U')‖ ≤ δ := by
  obtain ⟨n, W, hW, h1, h2, e1, e2, e3, e4, h3, C₀, hC₀, h4⟩ := exists_lift_high h hδ hδ1
  have hε' : 0 < min ε (δ / 8) := lt_min hε (by linarith)
  set m := (n + 2) * d with hm
  obtain ⟨C₁, hC₁, hh2⟩ := uniform_small hJ m (c := C₀) (by linarith) hε'
  set C := C₁ + 1 with hC
  have hC0 : 0 < C := by linarith
  refine ⟨n, W, hW, h1, h2, e1, e3, e4, min (δ / 2) (δ / (8 * C)), by positivity, C, hC0, ?_⟩
  intro E' κ I' _ _ _ _ _ _ V r ν hr hrV hν S' v' d' hS' hθ
  have hθ1 := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθ2 := lt_of_lt_of_le hθ (min_le_right _ _)
  refine ⟨?_, fun B' hB' U hU U' hU' => ?_⟩
  · have e : S' - (gam V S + dgo r ν) = (S' - (cj V W + dgo r ν)) + cj V (W - xop S (n + 1)) := by
      rw [cj_sub, gam]
      abel
    rw [e]
    have := (norm_cj_le V (W - xop S (n + 1))).trans h3
    refine (norm_add_le _ _).trans ?_
    linarith
  · obtain ⟨q₀, hq1, hq2, hq3⟩ := h4 U hU U' hU'
    have hB : 0 < Fintype.card (I × Bool) + (d - 1) := Nat.add_pos_left Fintype.card_pos _
    have hq0 : q₀.coeff 0 = 0 := X_pow_dvd_iff.1 hq1 0 hB
    set p := cut m q₀ with hp
    have hp0 : p.coeff 0 = 0 := by rw [hp, coeff_cut, hq0, ite_self]
    have hpc : ∀ i, ‖p.coeff i‖ ≤ C₀ := fun i => by
      rw [hp, coeff_cut]
      split_ifs
      · exact (norm_coeff_le_wt hq0 i).trans hq2
      · rw [norm_zero]
        linarith
    have hpB : X ^ (Fintype.card (I × Bool) + (d - 1)) ∣ p := X_pow_dvd_iff.2 fun k hk => by
      rw [hp, coeff_cut, X_pow_dvd_iff.1 hq1 k hk, ite_self]
    have hpm : ∀ i, m ≤ i → p.coeff i = 0 := fun i hi => by rw [hp, coeff_cut, ite_eq_right (by omega)]
    obtain ⟨q, hh1, hqp, g1, g2⟩ := hh2 p hp0 hpm hpc
    have hqB : X ^ (Fintype.card (I × Bool) + (d - 1)) ∣ q := by
      have h9 : q = p + (q - p) := by ring
      rw [h9]
      exact dvd_add hpB ((pow_dvd_pow X e2).trans hh1)
    have hqc : q.coeff 0 = 0 := X_pow_dvd_iff.1 hqB 0 hB
    -- the value at `W` has not changed
    have hqW : aeval W q = aeval W q₀ := by
      have e1 : aeval W p = aeval W q₀ := by
        rw [aeval_eq_sum_of_pow hW.pow, aeval_eq_sum_of_pow hW.pow]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [hp, coeff_cut, ite_eq_left (Finset.mem_range.1 hl)]
      obtain ⟨g, hg⟩ := hh1
      have e2 : q = p + g * X ^ m := by
        linear_combination hg
      rw [e2, map_add, map_mul, map_pow, aeval_X, hW.pow, mul_zero, add_zero, e1]
    set Δ := cj V (dl (n + 1) U U') with hΔ
    have hΔ1 : ‖Δ‖ ≤ 1 := (norm_cj_le V _).trans (norm_dl_le zero_le_one hU.1 hU'.1)
    set A₀ := cj V W + dgo r ν with hA₀
    have hA₀n : ‖A₀‖ ≤ 1 := norm_cj_add_dgo_le hr hrV zero_le_one hW.norm.le fun k =>
      (hS8 _ (hν k)).trans (by norm_num)
    have hqA : aeval A₀ q - Δ = cj V (aeval W q₀ - dl (n + 1) U U') + dgo r fun k => q.eval (ν k) := by
      rw [hA₀, aeval_add_dgo hr (fun k => by rw [cj_apply, hrV k, map_zero, map_zero])
        (fun k x => by rw [cj_apply]; exact inner_V_r hrV k _) ν hqc, aeval_cj V W hqc, hqW, cj_sub]
      abel
    have h5 : ‖aeval S' q - Δ‖ ≤ δ / 4 := by
      have e : aeval S' q - Δ = (aeval S' q - aeval A₀ q) + (aeval A₀ q - Δ) := by abel
      have h6 : ‖aeval S' q - aeval A₀ q‖ ≤ δ / 8 := by
        refine (price hS'.norm.le hA₀n q).trans ?_
        calc wt q * ‖S' - A₀‖ ≤ C * (δ / (8 * C)) :=
              mul_le_mul (g1.trans (by linarith)) hθ2.le (norm_nonneg _) hC0.le
          _ = δ / 8 := by field_simp
      have h7 : ‖aeval A₀ q - Δ‖ ≤ δ / 8 := by
        rw [hqA]
        exact norm_cj_add_dgo_le hr hrV (by linarith) hq3 fun k => (g2 _ (hν k)).trans (min_le_right _ _)
      rw [e]
      refine (norm_add_le _ _).trans ?_
      linarith
    have h6 : ‖aeval S' q‖ ≤ 1 + δ / 4 := by
      have : ‖aeval S' q‖ ≤ ‖aeval S' q - Δ‖ + ‖Δ‖ := by simpa using norm_add_le (aeval S' q - Δ) Δ
      linarith
    set s : ℝ := (1 + δ / 4)⁻¹ with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hs2 : s * (1 + δ / 4) = 1 := inv_mul_cancel₀ (by positivity)
    have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
    have hd1 : X ^ B' ∣ (s : ℂ) • q := by
      rw [smul_eq_C_mul]
      exact ((pow_dvd_pow X hB').trans hqB).mul_left _
    refine ⟨(s : ℂ) • q, hd1, ?_, fun z hz => ?_, hS'.aeval_mem_WW hd1 ?_, ?_⟩
    · rw [wt_smul, hsn]
      nlinarith [wt_nonneg q]
    · rw [eval_smul, smul_eq_mul, norm_mul, hsn]
      have h7 := (g2 z hz).trans (min_le_left _ _)
      nlinarith [norm_nonneg (q.eval z)]
    · rw [map_smul, norm_smul, hsn]
      nlinarith
    · have e : aeval S' ((s : ℂ) • q) - Δ = (s : ℂ) • (aeval S' q - Δ) - ((1 - s : ℝ) : ℂ) • Δ := by
        rw [map_smul, smul_sub, Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
        abel
      have h7 : ‖((1 - s : ℝ) : ℂ) • Δ‖ ≤ (1 - s) * 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_left hΔ1 (by linarith)
      have h8 : ‖(s : ℂ) • (aeval S' q - Δ)‖ ≤ δ / 4 := by
        rw [norm_smul, hsn]
        nlinarith [norm_nonneg (aeval S' q - Δ)]
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      nlinarith

end Lift

end FinInv.ContLat
