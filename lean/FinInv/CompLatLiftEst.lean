import FinInv.CompLatLift

/-!
# The estimate of the lift

The notation is that of `FinInv/CompLatLift.lean`. This is the estimate in the proof of Lemma 3.2 of T. S. Tomar,
"Compact lattices of invariant subspaces", version 3, in coordinates and for the maximum norms on the families; all
norms on a finite-dimensional space are equivalent, and the constants do not depend on `t`. For the credits see
`FinInv/CompLatLift.lean`.

* `lift_est`: there is a constant `C` such that for `0 < |t| ≤ 1` and every operator `B` with `‖B w‖ ≤ c ‖w‖` the
  following holds. Suppose that for some set `s` of indices `r`, which meets every row that occurs, the component
  `v_{rc}` of `B w` is `0` if `w` is the family with `u_{rc} = x` and all other coordinates `0`, for all `x`, all `c`
  and all `r ∈ s`. Then for every `x` there is `x'` such that the component `ν` of `B (j x)` has distance at most
  `C |t| ‖x‖` from `j x'`.

Proof. Let `e_{rc}(x)` be the family above; its norm is at most `C |t|⁻¹ ‖x‖` (`norm_lift_le`). By assumption the
components of `ω(B e_{rc}(x))` in the row `r` are `- t² g_{rc}`, so they are at most `C |t| ‖x‖`. The sum over `c` is
`ζ_r = ∑_c e_{rc}(x) = (j x, t x, (t² x at i if r = i), 0, 0)` (`lift_zeta`), and `ζ_r - ζ_none` has norm at most
`|t|² ‖x‖`. As `ω` has norm at most `C |t|⁻¹` (`norm_omega_le`), all components of `ω(B ζ_none)` are at most
`C |t| ‖x‖`. By the formula for `ω` the component `ν` of `B ζ_none` is close to `t⁻¹ j π`, and `ζ_none` is close to
`j x`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

section Est

variable {K M I J P D Y : Type} [Fintype K] [Fintype M] [Fintype I] [Fintype J] [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] (Φ : (K → D) ≃ₗ[ℂ] Y) (j : (M → D) →ₗ[ℂ] Y) (row col : K → P)
  (ρ : Option I → P) (γ : Option J → P)

theorem norm_ms_le (p : K → Prop) (x : K → D) : ‖ms p x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun k => ?_
  by_cases h : p k
  · rw [ms_pos h]
    exact norm_le_pi_norm x k
  · rw [ms_neg h, norm_zero]
    exact norm_nonneg x

/-- The components of a family are bounded by its norm. -/
theorem norm_fam (w : Fam K M I J D Y) : ‖w.1‖ ≤ ‖w‖ ∧ ‖w.2.1‖ ≤ ‖w‖ ∧ ‖w.2.2.1‖ ≤ ‖w‖ ∧ ‖w.2.2.2.1‖ ≤ ‖w‖ ∧
    ‖w.2.2.2.2‖ ≤ ‖w‖ := by
  have h1 := norm_snd_le w
  have h2 := (norm_snd_le w.2).trans h1
  have h3 := (norm_snd_le w.2.2).trans h2
  exact ⟨norm_fst_le w, (norm_fst_le w.2).trans h1, (norm_fst_le w.2.2).trans h2, (norm_fst_le w.2.2.2).trans h3,
    (norm_snd_le w.2.2.2).trans h3⟩

theorem norm_fam_le {w : Fam K M I J D Y} {c : ℝ} (h1 : ‖w.1‖ ≤ c) (h2 : ‖w.2.1‖ ≤ c) (h3 : ‖w.2.2.1‖ ≤ c)
    (h4 : ‖w.2.2.2.1‖ ≤ c) (h5 : ‖w.2.2.2.2‖ ≤ c) : ‖w‖ ≤ c :=
  norm_prod_le_iff.2 ⟨h1, norm_prod_le_iff.2 ⟨h2, norm_prod_le_iff.2 ⟨h3, norm_prod_le_iff.2 ⟨h4, h5⟩⟩⟩⟩

variable {a a' b : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hΦ : ∀ x, ‖Φ x‖ ≤ a * ‖x‖)
  (hΦ' : ∀ y, ‖Φ.symm y‖ ≤ a' * ‖y‖) (hj : ∀ x, ‖j x‖ ≤ b * ‖x‖)
include ha ha' hb hΦ' hj

theorem norm_su_le (u : Option I × Option J → M → D) :
    ‖su Φ j col γ u‖ ≤ Fintype.card (Option I × Option J) * (a' * (b * ‖u‖)) := by
  rw [su_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => a' * (b * ‖u‖)) fun q _ => ?_).trans (le_of_eq ?_))
  · refine (norm_ms_le _ _).trans ((hΦ' _).trans (mul_le_mul_of_nonneg_left ?_ ha'))
    exact (hj _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u q) hb)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

include hΦ in
/-- The norm of a family with `ω = 0` and `v = 0`. -/
theorem norm_lift_le {t : ℂ} (ht : t ≠ 0) (ht1 : ‖t‖ ≤ 1) (u : Option I × Option J → M → D) :
    ‖lift Φ j row col ρ γ ht (0, u, 0)‖ ≤
      (a * (Fintype.card (Option I × Option J) * (a' * b)) + Fintype.card (Option I) + 3) * ‖t‖⁻¹ * ‖u‖ := by
  have ht0 : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hi : 1 ≤ ‖t‖⁻¹ := (one_le_inv₀ ht0).2 ht1
  obtain ⟨N, hN⟩ : ∃ N, N = a * (Fintype.card (Option I × Option J) * (a' * b)) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    positivity
  rw [← hN]
  have hu := norm_nonneg u
  have hu' : ‖u‖ ≤ ‖t‖⁻¹ * ‖u‖ := le_mul_of_one_le_left hu hi
  have hw0 : 0 ≤ ‖t‖⁻¹ * ‖u‖ := by positivity
  have hcI : (0 : ℝ) ≤ Fintype.card (Option I) := Nat.cast_nonneg _
  -- every component is bounded by one of the three summands
  have key : ∀ c : ℝ, 0 ≤ c → c ≤ N + Fintype.card (Option I) + 3 → c * ‖u‖ ≤
      (N + Fintype.card (Option I) + 3) * ‖t‖⁻¹ * ‖u‖ := fun c hc h => by
    rw [mul_assoc]
    exact mul_le_mul h hu' hu (by linarith)
  refine norm_fam_le ?_ ?_ ?_ ?_ ?_
  · change ‖Φ (0 + su Φ j col γ u)‖ ≤ _
    rw [zero_add]
    refine le_trans ?_ (key N hN0 (by linarith))
    refine (hΦ _).trans ((mul_le_mul_of_nonneg_left (norm_su_le Φ j col γ ha ha' hb hΦ' hj u) ha).trans (le_of_eq ?_))
    rw [hN]
    ring
  · change ‖t • ∑ r, u (r, none)‖ ≤ _
    refine le_trans ?_ (key _ hcI (by linarith))
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht1).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun r _ => norm_le_pi_norm u (r, none)).trans (le_of_eq ?_)))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · refine le_trans ?_ (key 1 zero_le_one (by linarith))
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg hu).2 fun i => ?_
    change ‖t ^ 2 • u (some i, none)‖ ≤ _
    rw [norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht1)).trans (norm_le_pi_norm u _)
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => ?_
    change ‖t⁻¹ • (u (q.1, some q.2) - u (q.1, none))‖ ≤ _
    rw [norm_smul, norm_inv]
    have h1 := norm_sub_le (u (q.1, some q.2)) (u (q.1, none))
    have h2 := norm_le_pi_norm u (q.1, some q.2)
    have h3 := norm_le_pi_norm u (q.1, none)
    have h4 : ‖u (q.1, some q.2) - u (q.1, none)‖ ≤ 2 * ‖u‖ := by linarith
    refine (mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 ht0.le)).trans ?_
    have h5 : 2 * (‖t‖⁻¹ * ‖u‖) ≤ (N + Fintype.card (Option I) + 3) * (‖t‖⁻¹ * ‖u‖) :=
      mul_le_mul_of_nonneg_right (by linarith) hw0
    linarith
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => ?_
    change ‖(t ^ 2)⁻¹ • ((0 : K → D) - ms (fun k => row k = ρ q.1) 0)‖ ≤ _
    rw [map_zero, sub_zero, smul_zero, norm_zero]
    positivity

include hΦ in
/-- The norm of `ω`. -/
theorem norm_omega_le (hγ : Cols col γ) {t : ℂ} (ht : t ≠ 0) (ht1 : ‖t‖ ≤ 1) (w : Fam K M I J D Y) :
    ‖((lift Φ j row col ρ γ ht).symm w).1‖ ≤
      a' * (1 + b + Fintype.card (Option I × J) * (a * (a' * b))) * ‖t‖⁻¹ * ‖w‖ := by
  have ht0 : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hi : 1 ≤ ‖t‖⁻¹ := (one_le_inv₀ ht0).2 ht1
  obtain ⟨n1, n2, -, n4, -⟩ := norm_fam w
  have hw := norm_nonneg w
  have h1 := omega_eq Φ j row col ρ γ hγ ht w
  have h2 : ((lift Φ j row col ρ γ ht).symm w).1 = Φ.symm (w.1 - t⁻¹ • j w.2.1 -
      t • ∑ q : Option I × J, Φ (ms (fun k => col k = γ (some q.2)) (Φ.symm (j (w.2.2.2.1 q))))) := by
    rw [← h1, LinearEquiv.symm_apply_apply]
  have h3 : ‖t⁻¹ • j w.2.1‖ ≤ b * (‖t‖⁻¹ * ‖w‖) := by
    rw [norm_smul, norm_inv]
    refine (mul_le_mul_of_nonneg_left ((hj _).trans (mul_le_mul_of_nonneg_left n2 hb)) (inv_nonneg.2 ht0.le)).trans
      (le_of_eq ?_)
    ring
  have h4 : ‖t • ∑ q : Option I × J, Φ (ms (fun k => col k = γ (some q.2)) (Φ.symm (j (w.2.2.2.1 q))))‖ ≤
      Fintype.card (Option I × J) * (a * (a' * b)) * ‖w‖ := by
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht1).trans ((norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun _ => a * (a' * (b * ‖w‖))) fun q _ => ?_).trans (le_of_eq ?_)))
    · refine (hΦ _).trans (mul_le_mul_of_nonneg_left ((norm_ms_le _ _).trans ((hΦ' _).trans
        (mul_le_mul_of_nonneg_left ((hj _).trans (mul_le_mul_of_nonneg_left ?_ hb)) ha'))) ha)
      exact (norm_le_pi_norm _ q).trans n4
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
  have h5 : ‖w‖ ≤ ‖t‖⁻¹ * ‖w‖ := le_mul_of_one_le_left hw hi
  have h6 : Fintype.card (Option I × J) * (a * (a' * b)) * ‖w‖ ≤
      Fintype.card (Option I × J) * (a * (a' * b)) * (‖t‖⁻¹ * ‖w‖) := mul_le_mul_of_nonneg_left h5 (by positivity)
  rw [h2]
  refine (hΦ' _).trans ?_
  rw [mul_assoc a', mul_assoc a']
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)) ha'
  linarith

omit ha ha' hb hΦ' hj in
/-- **The families** `ζ_r = ∑_c e_{rc}(x)`. -/
theorem lift_zeta (hγ : Cols col γ) [DecidableEq I] {t : ℂ} (ht : t ≠ 0) (r : Option I) (x : M → D) :
    lift Φ j row col ρ γ ht (0, fun q => if q.1 = r then x else 0, 0) =
      (j x, t • x, fun i => if some i = r then t ^ 2 • x else 0, 0, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · change Φ (0 + su Φ j col γ fun q => if q.1 = r then x else 0) = j x
    rw [zero_add, su_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp only [ite_true]
      rw [sum_ms col γ hγ, LinearEquiv.apply_symm_apply]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun c _ => ?_
      dsimp only
      rw [ite_eq_right hr', map_zero, map_zero, map_zero]
    · exact fun h => absurd (Finset.mem_univ r) h
  · change t • ∑ r', (if r' = r then x else 0) = t • x
    rw [Finset.sum_ite_eq' Finset.univ r, ite_eq_left (Finset.mem_univ r)]
  · refine funext fun i => ?_
    change t ^ 2 • (if some i = r then x else 0) = if some i = r then t ^ 2 • x else 0
    split_ifs
    · rfl
    · exact smul_zero _
  · refine funext fun q => ?_
    change t⁻¹ • ((if q.1 = r then x else 0) - if q.1 = r then x else 0) = 0
    rw [sub_self, smul_zero]
  · refine funext fun q => ?_
    change (t ^ 2)⁻¹ • ((0 : K → D) - ms (fun k => row k = ρ q.1) 0) = 0
    rw [map_zero, sub_zero, smul_zero]

omit ha ha' hb hΦ' hj in
/-- The components of `ω` in one row, if a component `v` is `0`. -/
theorem norm_row_le {t : ℂ} (ht : t ≠ 0) (w : Fam K M I J D Y) (q : Option I × Option J)
    (hv : ((lift Φ j row col ρ γ ht).symm w).2.2 q = 0) :
    ‖ms (fun k => row k = ρ q.1) ((lift Φ j row col ρ γ ht).symm w).1‖ ≤ ‖t‖ ^ 2 * ‖w‖ := by
  obtain ⟨x, hx⟩ : ∃ x, x = (lift Φ j row col ρ γ ht).symm w := ⟨_, rfl⟩
  have h1 : lift Φ j row col ρ γ ht x = w := by rw [hx, LinearEquiv.apply_symm_apply]
  rw [← hx] at hv ⊢
  have h2 : (t ^ 2)⁻¹ • (x.2.2 q - ms (fun k => row k = ρ q.1) x.1) = w.2.2.2.2 q :=
    congrArg (fun w : Fam K M I J D Y => w.2.2.2.2 q) h1
  have h3 : ms (fun k => row k = ρ q.1) x.1 = -(t ^ 2 • w.2.2.2.2 q) := by
    rw [← h2, smul_inv_smul₀ (pow_ne_zero 2 ht), hv, zero_sub, neg_neg]
  rw [h3, norm_neg, norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ q).trans (norm_fam w).2.2.2.2) (by positivity)

include hΦ in
/-- **The estimate.** -/
theorem lift_est (hγ : Cols col γ) {c : ℝ} (hc : 0 ≤ c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℂ} (ht : t ≠ 0), ‖t‖ ≤ 1 →
    ∀ B : Fam K M I J D Y →ₗ[ℂ] Fam K M I J D Y, (∀ w, ‖B w‖ ≤ c * ‖w‖) → ∀ s : Set (Option I),
      (∀ k, ∃ r ∈ s, ρ r = row k) →
      (∀ r ∈ s, ∀ (d : Option J) (u : Option I × Option J → M → D), (∀ q, q ≠ (r, d) → u q = 0) →
        ((lift Φ j row col ρ γ ht).symm (B (lift Φ j row col ρ γ ht (0, u, 0)))).2.2 (r, d) = 0) →
      ∀ x : M → D, ∃ x' : M → D, ‖(B (incl (j x))).1 - j x'‖ ≤ C * ‖t‖ * ‖x‖ := by
  classical
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = a * (Fintype.card (Option I × Option J) * (a' * b)) + Fintype.card (Option I) + 3 :=
    ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = a' * (1 + b + Fintype.card (Option I × J) * (a * (a' * b))) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = Fintype.card (Option J) * (c * C₁) + C₂ * c := ⟨_, rfl⟩
  obtain ⟨C₄, hC₄⟩ : ∃ C₄, C₄ = Fintype.card (Option I × J) * (a * (a' * b)) * (c * (b + 1)) := ⟨_, rfl⟩
  have p1 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have p2 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have p3 : 0 ≤ C₃ := by rw [hC₃]; positivity
  have p4 : 0 ≤ C₄ := by rw [hC₄]; positivity
  refine ⟨a * C₃ + C₄ + c, by positivity, fun {t} ht ht1 B hB s hs hv x => ?_⟩
  have ht0 : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hx := norm_nonneg x
  obtain ⟨L, hL⟩ : ∃ L, L = lift Φ j row col ρ γ ht := ⟨_, rfl⟩
  rw [← hL] at hv
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Option I → Fam K M I J D Y, ζ = fun r => L (0, fun q => if q.1 = r then x else 0, 0) :=
    ⟨_, rfl⟩
  have hζ' : ∀ r, ζ r = (j x, t • x, fun i => if some i = r then t ^ 2 • x else 0, 0, 0) := fun r => by
    rw [hζ, hL]
    exact lift_zeta Φ j row col ρ γ hγ ht r x
  -- all components of `ω(B ζ_none)`
  have h1 : ∀ r ∈ s, ‖ms (fun k => row k = ρ r) (L.symm (B (ζ none))).1‖ ≤ C₃ * ‖t‖ * ‖x‖ := fun r hr => by
    obtain ⟨el, hel⟩ : ∃ el : Option J → Option I × Option J → M → D, el = fun d q => if q = (r, d) then x else 0 :=
      ⟨_, rfl⟩
    have e1 : ζ r = ∑ d, L (0, el d, 0) := by
      rw [← map_sum, hζ]
      dsimp only
      congr 1
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [Prod.fst_sum]
        exact Finset.sum_const_zero.symm
      · rw [Prod.snd_sum, Prod.fst_sum]
        refine funext fun q => ?_
        rw [Finset.sum_apply, hel]
        dsimp only
        by_cases h : q.1 = r
        · rw [ite_eq_left h, Finset.sum_eq_single q.2]
          · rw [ite_eq_left (by rw [← h])]
          · intro d _ hd
            exact ite_eq_right fun h' => hd (by rw [h'])
          · exact fun h => absurd (Finset.mem_univ _) h
        · rw [ite_eq_right h]
          exact (Finset.sum_eq_zero fun d _ => ite_eq_right fun h' => h (by rw [h'])).symm
      · rw [Prod.snd_sum, Prod.snd_sum]
        exact Finset.sum_const_zero.symm
    have e2 : ∀ d, ‖ms (fun k => row k = ρ r) (L.symm (B (L (0, el d, 0)))).1‖ ≤ c * C₁ * ‖t‖ * ‖x‖ := fun d => by
      have e3 : ‖el d‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg hx).2 fun q => by
        rw [hel]
        dsimp only
        split_ifs
        · exact le_rfl
        · rw [norm_zero]
          exact hx
      have e4 := hv r hr d (el d) fun q hq => by
        rw [hel]
        exact ite_eq_right hq
      rw [hL] at e4 ⊢
      refine (norm_row_le Φ j row col ρ γ ht _ (r, d) e4).trans ?_
      have e5 := norm_lift_le Φ j row col ρ γ ha ha' hb hΦ hΦ' hj ht ht1 (el d)
      rw [← hC₁] at e5
      have e6 : ‖lift Φ j row col ρ γ ht (0, el d, 0)‖ ≤ C₁ * ‖t‖⁻¹ * ‖x‖ :=
        e5.trans (mul_le_mul_of_nonneg_left e3 (by positivity))
      refine (mul_le_mul_of_nonneg_left ((hB _).trans (mul_le_mul_of_nonneg_left e6 hc)) (by positivity)).trans
        (le_of_eq ?_)
      field_simp
    have e3 : ζ none = ζ r - (ζ r - ζ none) := (sub_sub_cancel _ _).symm
    have e4 : ‖ζ r - ζ none‖ ≤ ‖t‖ ^ 2 * ‖x‖ := by
      have hz : 0 ≤ ‖t‖ ^ 2 * ‖x‖ := by positivity
      rw [hζ', hζ']
      refine norm_fam_le ?_ ?_ ?_ ?_ ?_
      · change ‖j x - j x‖ ≤ _
        rwa [sub_self, norm_zero]
      · change ‖t • x - t • x‖ ≤ _
        rwa [sub_self, norm_zero]
      · refine (pi_norm_le_iff_of_nonneg hz).2 fun i => ?_
        change ‖(if some i = r then t ^ 2 • x else 0) - if some i = none then t ^ 2 • x else 0‖ ≤ _
        rw [ite_eq_right (Option.some_ne_none i), sub_zero]
        split_ifs
        · rw [norm_smul, norm_pow]
        · rwa [norm_zero]
      · change ‖(0 : Option I × J → M → D) - 0‖ ≤ _
        rwa [sub_self, norm_zero]
      · change ‖(0 : Option I × Option J → K → D) - 0‖ ≤ _
        rwa [sub_self, norm_zero]
    have e5 : ms (fun k => row k = ρ r) (L.symm (B (ζ none))).1 =
        ∑ d, ms (fun k => row k = ρ r) (L.symm (B (L (0, el d, 0)))).1 -
          ms (fun k => row k = ρ r) (L.symm (B (ζ r - ζ none))).1 := by
      rw [← map_sum, ← Prod.fst_sum, ← map_sum, ← map_sum, ← e1, ← map_sub, ← Prod.fst_sub, ← map_sub, ← map_sub,
        ← e3]
    have e6 : ‖ms (fun k => row k = ρ r) (L.symm (B (ζ r - ζ none))).1‖ ≤ C₂ * c * ‖t‖ * ‖x‖ := by
      refine (norm_ms_le _ _).trans ?_
      have e7 := norm_omega_le Φ j row col ρ γ ha ha' hb hΦ hΦ' hj hγ ht ht1 (B (ζ r - ζ none))
      rw [← hC₂] at e7
      rw [hL]
      refine e7.trans ((mul_le_mul_of_nonneg_left ((hB _).trans (mul_le_mul_of_nonneg_left e4 hc))
        (by positivity)).trans (le_of_eq ?_))
      field_simp
    rw [e5]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => e2 d))
      e6).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hC₃]
    ring
  have h2 : ‖(L.symm (B (ζ none))).1‖ ≤ C₃ * ‖t‖ * ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
    obtain ⟨r, hr, hrk⟩ := hs k
    have h3 := (norm_le_pi_norm (ms (fun k => row k = ρ r) (L.symm (B (ζ none))).1) k).trans (h1 r hr)
    rwa [ms_pos (p := fun k => row k = ρ r) hrk.symm] at h3
  -- the formula for `ω`
  obtain ⟨w, hw⟩ : ∃ w, w = B (ζ none) := ⟨_, rfl⟩
  have h3 := omega_eq Φ j row col ρ γ hγ ht w
  rw [← hL, hw] at h3
  rw [← hw] at h2 h3
  have h4 : ‖w‖ ≤ c * ((b + 1) * ‖x‖) := by
    rw [hw]
    refine (hB _).trans (mul_le_mul_of_nonneg_left ?_ hc)
    have hz : 0 ≤ (b + 1) * ‖x‖ := by positivity
    have hz' : ‖x‖ ≤ (b + 1) * ‖x‖ := le_mul_of_one_le_left hx (by linarith)
    rw [hζ']
    refine norm_fam_le ((hj x).trans (mul_le_mul_of_nonneg_right (by linarith) hx)) ?_ ?_ ?_ ?_
    · change ‖t • x‖ ≤ _
      rw [norm_smul]
      exact (mul_le_of_le_one_left hx ht1).trans hz'
    · refine (pi_norm_le_iff_of_nonneg hz).2 fun i => ?_
      change ‖if some i = none then t ^ 2 • x else 0‖ ≤ _
      rwa [ite_eq_right (Option.some_ne_none i), norm_zero]
    · change ‖(0 : Option I × J → M → D)‖ ≤ _
      rwa [norm_zero]
    · change ‖(0 : Option I × Option J → K → D)‖ ≤ _
      rwa [norm_zero]
  have h5 : ‖t • ∑ q : Option I × J, Φ (ms (fun k => col k = γ (some q.2)) (Φ.symm (j (w.2.2.2.1 q))))‖ ≤
      C₄ * ‖t‖ * ‖x‖ := by
    rw [norm_smul]
    have h6 : ‖∑ q : Option I × J, Φ (ms (fun k => col k = γ (some q.2)) (Φ.symm (j (w.2.2.2.1 q))))‖ ≤
        Fintype.card (Option I × J) * (a * (a' * (b * (c * ((b + 1) * ‖x‖))))) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => a * (a' * (b * (c * ((b + 1) * ‖x‖)))))
        fun q _ => ?_).trans (le_of_eq ?_))
      · refine (hΦ _).trans (mul_le_mul_of_nonneg_left ((norm_ms_le _ _).trans ((hΦ' _).trans
          (mul_le_mul_of_nonneg_left ((hj _).trans (mul_le_mul_of_nonneg_left ?_ hb)) ha'))) ha)
        exact ((norm_le_pi_norm _ q).trans (norm_fam w).2.2.2.1).trans h4
      · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left h6 ht0.le).trans (le_of_eq ?_)
    rw [hC₄]
    ring
  refine ⟨t⁻¹ • w.2.1, ?_⟩
  have h6 : (B (incl (j x))).1 - j (t⁻¹ • w.2.1) = Φ (L.symm w).1 +
      t • ∑ q : Option I × J, Φ (ms (fun k => col k = γ (some q.2)) (Φ.symm (j (w.2.2.2.1 q)))) -
        (B (ζ none - incl (j x))).1 := by
    rw [h3, map_sub, ← hw, Prod.fst_sub, map_smul]
    abel
  have h7 : ‖(B (ζ none - incl (j x))).1‖ ≤ c * ‖t‖ * ‖x‖ := by
    refine ((norm_fam _).1.trans (hB _)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    have hz : 0 ≤ ‖t‖ * ‖x‖ := by positivity
    rw [hζ']
    refine norm_fam_le ?_ ?_ ?_ ?_ ?_
    · change ‖j x - j x‖ ≤ _
      rwa [sub_self, norm_zero]
    · change ‖t • x - 0‖ ≤ _
      rw [sub_zero, norm_smul]
    · refine (pi_norm_le_iff_of_nonneg hz).2 fun i => ?_
      change ‖(if some i = none then t ^ 2 • x else 0) - 0‖ ≤ _
      rwa [ite_eq_right (Option.some_ne_none i), sub_zero, norm_zero]
    · change ‖(0 : Option I × J → M → D) - 0‖ ≤ _
      rwa [sub_self, norm_zero]
    · change ‖(0 : Option I × Option J → K → D) - 0‖ ≤ _
      rwa [sub_self, norm_zero]
  have h8 := (hΦ (L.symm w).1).trans (mul_le_mul_of_nonneg_left h2 ha)
  rw [h6]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h8 h5)) h7).trans (le_of_eq ?_))
  ring

end Est

end FinInv.CompLat
