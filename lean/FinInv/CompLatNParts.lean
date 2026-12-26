import FinInv.CompLatNSpace

/-!
# Parts (a) to (d) for the level with the additional summand

The notation is that of `FinInv/CompLatNSpace.lean`: `(E, S)` is a level, `S'` is the operator `Sn` on `W ⊕ W ⊕ E`, and
`u` is a bound for the norm of the map `T : W → E`. By `Sn_aeval` the summand `W ⊕ W` contributes to `q(S')`, `z² ∣ q`,
only a term with the factor `u`. So the properties (a) to (d) of Proposition 4.6 of T. S. Tomar, "Compact lattices of
invariant subspaces", version 3, for `E` imply the same properties for `W ⊕ W ⊕ E`, with slightly larger errors, if `u`
is small.

* `norm_Sn_sub_le`, `norm_aeval_Sn_sub_le`, `norm_sum_Sn_sub_le`: the distance of `S'`, `q(S')` and
  `∑_i g_i(S') pr'_i` from the corresponding operator on `E`, extended by `0`. The bounds of the last two do not depend
  on `t₁`.
* `add_a`, `add_b`, `add_c`, `add_d`: the four parts.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP.Base41 Classical

section Norms

variable {I : Type} [Fintype I] [DecidableEq I] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : I → E} {t₁ t u : ℝ}

theorem norm_aeval_le_wt (hS : ‖S‖ ≤ 1) (r : ℂ[X]) : ‖aeval S r‖ ≤ wt (r * X ^ 2) := by
  have h1 : (r * X ^ 2 : ℂ[X]).natDegree < r.natDegree + 1 + 2 := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_X_pow]
    omega
  rw [wt_eq h1, aeval_eq_sum_range, Finset.sum_range_succ' _ (r.natDegree + 1 + 1),
    Finset.sum_range_succ' _ (r.natDegree + 1)]
  have h2 : ∀ i ∈ Finset.range (r.natDegree + 1), ‖r.coeff i • S ^ i‖ ≤
      ((i + 1 + 1 : ℕ) : ℝ) * ‖(r * X ^ 2 : ℂ[X]).coeff (i + 1 + 1)‖ := fun i _ => by
    rw [show i + 1 + 1 = i + 2 from rfl, coeff_mul_X_pow, norm_smul]
    have h3 : ‖S ^ i‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [pow_zero]
        exact ContinuousLinearMap.norm_id_le
      · exact (norm_pow_le' S hi).trans (pow_le_one₀ (norm_nonneg _) hS)
    have h4 : (1 : ℝ) ≤ ((i + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i + 2)
    calc ‖r.coeff i‖ * ‖S ^ i‖ ≤ ‖r.coeff i‖ * 1 := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = 1 * ‖r.coeff i‖ := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  refine (norm_sum_le_of_le _ h2).trans ?_
  have h5 : 0 ≤ ((0 + 1 : ℕ) : ℝ) * ‖(r * X ^ 2 : ℂ[X]).coeff (0 + 1)‖ := by positivity
  have h6 : 0 ≤ ((0 : ℕ) : ℝ) * ‖(r * X ^ 2 : ℂ[X]).coeff 0‖ := by positivity
  linarith

theorem cj_en (A : E →L[ℂ] E) (y : NSp I E) : cj (en (I := I)) A y = en (A y.snd) := by rw [cj_apply, iadj_en]

theorem norm_tail_le (hS : ‖S‖ ≤ 1) (ht₁ : 0 ≤ t₁) (ht₁' : t₁ ≤ 1) (hT : ‖Tn v t‖ ≤ u) (y : NSp I E) :
    ‖(t₁ : ℂ) • Tn v t y.fst.fst + S (Tn v t y.fst.snd)‖ ≤ 2 * u * ‖y‖ := by
  obtain ⟨h1, h2, -⟩ := norm_parts_le y
  have hu : 0 ≤ u := (norm_nonneg _).trans hT
  have h3 : ∀ a : NW I, ‖a‖ ≤ ‖y‖ → ‖Tn v t a‖ ≤ u * ‖y‖ := fun a ha =>
    ((Tn v t).le_of_opNorm_le hT a).trans (mul_le_mul_of_nonneg_left ha hu)
  have h4 : ‖(t₁ : ℂ) • Tn v t y.fst.fst‖ ≤ u * ‖y‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht₁]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht₁').trans (h3 _ h1)
  have h5 : ‖S (Tn v t y.fst.snd)‖ ≤ u * ‖y‖ := by
    have h6 := S.le_of_opNorm_le hS (Tn v t y.fst.snd)
    rw [one_mul] at h6
    exact h6.trans (h3 _ h2)
  refine (norm_add_le _ _).trans ?_
  linarith

theorem norm_Sn_sub_le (ht₁ : 0 ≤ t₁) (hT : ‖Tn v t‖ ≤ u) : ‖Sn S v t₁ t - cj (en (I := I)) S‖ ≤ t₁ + u := by
  have hu : 0 ≤ u := (norm_nonneg _).trans hT
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  obtain ⟨h1, h2, -⟩ := norm_parts_le y
  have h3 : (Sn S v t₁ t - cj (en (I := I)) S) y = mk 0 ((t₁ : ℂ) • y.fst.fst) (Tn v t y.fst.snd) := by
    rw [_root_.sub_apply, cj_en, sub_eq_iff_eq_add, en_apply, mk_add, add_zero, add_zero]
    rfl
  rw [h3]
  refine (norm_mk_le _ _ _).trans ?_
  rw [norm_zero, zero_add, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht₁]
  have h4 := mul_le_mul_of_nonneg_left h1 ht₁
  have h5 := ((Tn v t).le_of_opNorm_le hT y.fst.snd).trans (mul_le_mul_of_nonneg_left h2 hu)
  linarith

theorem norm_aeval_Sn_sub_le (hS : ‖S‖ ≤ 1) (ht₁ : 0 ≤ t₁) (ht₁' : t₁ ≤ 1) (hT : ‖Tn v t‖ ≤ u) {q : ℂ[X]}
    (hq : X ^ 2 ∣ q) : ‖aeval (Sn S v t₁ t) q - cj (en (I := I)) (aeval S q)‖ ≤ wt q * (2 * u) := by
  obtain ⟨r, rfl⟩ := hq
  rw [mul_comm (X ^ 2) r]
  have hu : 0 ≤ u := (norm_nonneg _).trans hT
  have hw := wt_nonneg (r * X ^ 2)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [_root_.sub_apply, cj_en, Sn_aeval, map_add, add_sub_cancel_left, (en (I := I) (E := E)).norm_map]
  refine ((aeval S r).le_of_opNorm_le (norm_aeval_le_wt hS r) _).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_tail_le hS ht₁ ht₁' hT y) hw).trans (le_of_eq ?_)
  ring

variable {d : ℕ} (h : IsLevel S v d) (h' : IsLevel (Sn S v t₁ t) (fun i => mk (bw t i) 0 0) (d + 2))

theorem pr_en (ht : 0 < t) (i : I) (x : E) : h'.pr i (en x) = en (h.pr i x) := by
  rw [pr_Sn h ht h', en_apply, en_apply]
  change mk (cf t i 0 • bw t i) (cf t i 0 • bw t i) (h.pr i x) = _
  rw [map_zero, zero_smul]

theorem snd_pr (ht : 0 < t) (i : I) (y : NSp I E) : (h'.pr i y).snd = h.pr i y.snd := by
  rw [pr_Sn h ht h']
  rfl

/-- One block. -/
theorem aeval_Sn_pr (ht : 0 < t) (r : ℂ[X]) (i : I) (y : NSp I E) : aeval (Sn S v t₁ t) (r * X ^ 2) (h'.pr i y) =
    en (aeval S (r * X ^ 2) (h.pr i y.snd)) +
      en (aeval S r (h.pr i ((t₁ : ℂ) • Tn v t y.fst.fst + S (Tn v t y.fst.snd)))) := by
  have h1 : h.pr i (S (Tn v t y.fst.snd)) = S (h.pr i (Tn v t y.fst.snd)) :=
    (DFunLike.congr_fun (h.pr_comm i) (Tn v t y.fst.snd)).symm
  rw [pr_Sn h ht h', Sn_aeval, ← map_add, map_add (h.pr i), map_smul, h1, pr_Tn h ht, pr_Tn h ht]
  rfl

theorem norm_sum_Sn_sub_le (ht₁ : 0 ≤ t₁) (ht₁' : t₁ ≤ 1) (ht : 0 < t) (hT : ‖Tn v t‖ ≤ u) {g : I → ℂ[X]}
    (hg : ∀ i, X ^ 2 ∣ g i) : ‖∑ i, aeval (Sn S v t₁ t) (g i) * h'.pr i - cj (en (I := I)) 
      (∑ i, aeval S (g i) * h.pr i)‖ ≤
      (∑ i, wt (g i) * ‖h.pr i‖) * (2 * u) := by
  have hu : 0 ≤ u := (norm_nonneg _).trans hT
  have h0 : 0 ≤ ∑ i, wt (g i) * ‖h.pr i‖ := Finset.sum_nonneg fun i _ => mul_nonneg (wt_nonneg _) (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  obtain ⟨w, hw⟩ : ∃ w, w = (t₁ : ℂ) • Tn v t y.fst.fst + S (Tn v t y.fst.snd) := ⟨_, rfl⟩
  have hw' : ‖w‖ ≤ 2 * u * ‖y‖ := hw ▸ norm_tail_le h.norm.le ht₁ ht₁' hT y
  choose r hr using hg
  have h1 : ∀ i, g i = r i * X ^ 2 := fun i => by rw [hr i, mul_comm]
  have h2 : (∑ i, aeval (Sn S v t₁ t) (g i) * h'.pr i - cj (en (I := I)) (∑ i, aeval S (g i) * h.pr i)) y =
      ∑ i, en (aeval S (r i) (h.pr i w)) := by
    rw [_root_.sub_apply, cj_en, sum_apply, sum_apply, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [clm_mul_apply, clm_mul_apply, h1 i, aeval_Sn_pr h h' ht, add_sub_cancel_left, hw]
  rw [h2]
  have h3 : ∀ i ∈ Finset.univ, ‖(en (I := I) (aeval S (r i) (h.pr i w)))‖ ≤ wt (g i) * ‖h.pr i‖ * ‖w‖ :=
    fun i _ => by
      rw [(en (I := I) (E := E)).norm_map, h1 i, mul_assoc]
      exact ((aeval S (r i)).le_of_opNorm_le (norm_aeval_le_wt h.norm.le (r i)) _).trans
        (mul_le_mul_of_nonneg_left ((h.pr i).le_opNorm w) (wt_nonneg _))
  refine (norm_sum_le_of_le _ h3).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left hw' h0).trans (le_of_eq ?_)
  ring

end Norms

/-! ### The four parts -/

/-- The error of a scaled approximation. -/
theorem norm_smul_sub_lt {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {x y a : Z} {c η δ : ℝ} (hc : 0 < c)
    (hcη : c * (1 + η) = 1) (hη : 0 ≤ η) (hxy : ‖x - y‖ ≤ η) (ha : ‖a‖ ≤ 1) (hya : ‖y - a‖ < δ / 2)
    (hδ : η + δ / 2 + η < δ) : ‖(c : ℂ) • x - a‖ < δ := by
  have hc1 : c ≤ 1 := by
    have := mul_nonneg hc.le hη
    linarith
  have h1 : (c : ℂ) • x - a = (c : ℂ) • (x - y) + (c : ℂ) • (y - a) - ((1 - c : ℝ) : ℂ) • a := by
    rw [smul_sub, smul_sub, Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
    abel
  rw [h1]
  refine lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) ?_
  rw [norm_smul, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc.le,
    Real.norm_of_nonneg (show 0 ≤ 1 - c by linarith)]
  have h2 := mul_le_of_le_one_left (norm_nonneg (x - y)) hc1
  have h3 := mul_le_of_le_one_left (norm_nonneg (y - a)) hc1
  have h4 := mul_le_of_le_one_right (show 0 ≤ 1 - c by linarith) ha
  have h5 := mul_le_of_le_one_left hη hc1
  linarith

section Parts

variable {I : Type} [Fintype I] [DecidableEq I] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : I → E} {t₁ t u : ℝ} {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] (V : F →ₗᵢ[ℂ] E)

theorem iadj_en_comp (y : NSp I E) : iadj (en.comp V) y = iadj V y.snd := ext_inner_left ℂ fun x => by
  rw [inner_iadj, inner_iadj, ← iadj_en, inner_iadj]
  rfl

theorem cj_en_comp (A : F →L[ℂ] F) : cj (en (I := I).comp V) A = cj (en (I := I)) (cj V A) :=
  ContinuousLinearMap.ext fun y => by
    rw [cj_apply, iadj_en_comp, cj_en, cj_apply]
    rfl

/-- Part (a). -/
theorem add_a (ht₁ : 0 ≤ t₁) (hT : ‖Tn v t‖ ≤ u) {κ : Type} [Fintype κ] {r : κ → E} {ν : κ → ℂ} {A : F →L[ℂ] F} :
    ‖Sn S v t₁ t - (cj (en.comp V) A + dgo (fun k => en (r k)) ν)‖ ≤ t₁ + u + ‖S - (cj V A + dgo r ν)‖ := by
  have h1 : Sn S v t₁ t - (cj (en.comp V) A + dgo (fun k => en (r k)) ν) =
      (Sn S v t₁ t - cj (en (I := I)) S) + cj (en (I := I)) (S - (cj V A + dgo r ν)) := by
    rw [cj_en_comp, cj_sub, cj_add, cj_dgo]
    abel
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add (norm_Sn_sub_le ht₁ hT) (norm_cj_le _ _))

variable {d : ℕ} (h : IsLevel S v d) (h' : IsLevel (Sn S v t₁ t) (fun i => mk (bw t i) 0 0) (d + 2))

include h in
/-- Part (b), for one polynomial. -/
theorem add_b (ht₁ : 0 ≤ t₁) (ht₁' : t₁ ≤ 1) (hT : ‖Tn v t‖ ≤ u) {q : ℂ[X]} (hq : X ^ 2 ∣ q) {C ε δ : ℝ}
    (hC : wt q ≤ C) {Sig : Set ℂ} (hε : ∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) (hq1 : ‖aeval S q‖ ≤ 1)
    {A : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) (hqA : ‖aeval S q - A‖ < δ / 2) (hu : C * (2 * u) ≤ δ / 8) :
    ∃ q' : ℂ[X], X ^ 2 ∣ q' ∧ wt q' ≤ C ∧
      (∀ z ∈ Sig, ‖q'.eval z‖ ≤ ε) ∧ aeval (Sn S v t₁ t) q' ∈ h'.WW 2 ∧
        ‖aeval (Sn S v t₁ t) q' - cj (en (I := I)) A‖ < δ := by
  have hu0 : 0 ≤ u := (norm_nonneg _).trans hT
  have hC0 : 0 ≤ C := (wt_nonneg q).trans hC
  obtain ⟨η, hη⟩ : ∃ η, η = C * (2 * u) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by
    rw [hη]
    positivity
  have h0 : η + δ / 2 + η < δ := by
    have h1 := lt_of_le_of_lt (norm_nonneg _) hqA
    rw [← hη] at hu
    linarith
  have h1 : ‖aeval (Sn S v t₁ t) q - cj (en (I := I)) (aeval S q)‖ ≤ η := by
    rw [hη]
    exact (norm_aeval_Sn_sub_le h.norm.le ht₁ ht₁' hT hq).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 + η)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  have hcη : c * (1 + η) = 1 := by
    rw [hc]
    exact inv_mul_cancel₀ (by positivity)
  have hc1 : c ≤ 1 := by
    have := mul_nonneg hc0.le hη0
    linarith
  have hcn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc0.le]
  have hq2 : X ^ 2 ∣ (c : ℂ) • q := by
    rw [smul_eq_C_mul]
    exact hq.mul_left _
  have h2 : ‖aeval (Sn S v t₁ t) q‖ ≤ 1 + η := by
    have h3 := norm_le_norm_add_norm_sub (cj (en (I := I)) (aeval S q)) (aeval (Sn S v t₁ t) q)
    have h4 := norm_cj_le (en (I := I) (E := E)) (aeval S q)
    rw [norm_sub_rev] at h3
    linarith
  refine ⟨(c : ℂ) • q, hq2, ?_, fun z hz => ?_, h'.aeval_mem_WW hq2 ?_, ?_⟩
  · rw [wt_smul, hcn]
    exact (mul_le_of_le_one_left (wt_nonneg q) hc1).trans hC
  · rw [eval_smul, norm_smul, hcn]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans (hε z hz)
  · rw [map_smul, norm_smul, hcn, ← hcη]
    exact mul_le_mul_of_nonneg_left h2 hc0.le
  · have h3 : ‖cj (en (I := I)) (aeval S q) - cj (en (I := I)) A‖ < δ / 2 := by
      rw [← cj_sub]
      exact (norm_cj_le _ _).trans_lt hqA
    rw [map_smul]
    exact norm_smul_sub_lt hc0 hcη hη0 h1 ((norm_cj_le _ A).trans hA) h3 h0

end Parts

section Blocks

variable {P : Type} [Lattice P] [BoundedOrder P] [Fintype P] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : Om P → E} {t₁ t u : ℝ} {d : ℕ} (h : IsLevel S v d)
  (h' : IsLevel (Sn S v t₁ t) (fun i => mk (bw t i) 0 0) (d + 2))

theorem en_mem_bl (ht : 0 < t) {Q : Om P → Prop} {x : E} (hx : x ∈ bl h Q) : en x ∈ bl h' Q := fun p hp => by
  rw [pr_en h h' ht, hx p hp, map_zero]

theorem snd_mem_bl (ht : 0 < t) {Q : Om P → Prop} {y : NSp (Om P) E} (hy : y ∈ bl h' Q) : y.snd ∈ bl h Q :=
  fun p hp => by
    rw [← snd_pr h h' ht, hy p hp]
    rfl

theorem inner_en (x : E) (y : NSp (Om P) E) : inner ℂ (en x) y = inner ℂ x y.snd := by rw [← iadj_en, inner_iadj]

theorem inner_en_bl (ht : 0 < t) {Q : Om P → Prop} {x : E} (hx : ∀ g ∈ bl h Q, inner ℂ x g = 0) :
    ∀ g ∈ bl h' Q, inner ℂ (en x) g = 0 := fun g hg => by
  rw [inner_en]
  exact hx _ (snd_mem_bl h h' ht hg)

/-- Part (c). -/
theorem add_c (ht : 0 < t) {L : P} {x' x'' : E} {c : ℝ}
    (hc : (∃ y ∈ bl h (Sel false L), ‖x' - y‖ ≤ c) ∧ ∃ y, (∀ g ∈ bl h (Sel true L), inner ℂ y g = 0) ∧ ‖x'' - y‖ ≤ c) :
    (∃ y ∈ bl h' (Sel false L), ‖en x' - y‖ ≤ c) ∧
      ∃ y, (∀ g ∈ bl h' (Sel true L), inner ℂ y g = 0) ∧ ‖en x'' - y‖ ≤ c := by
  obtain ⟨⟨y, hy, h1⟩, z, hz, h2⟩ := hc
  refine ⟨⟨en y, en_mem_bl h h' ht hy, ?_⟩, en z, inner_en_bl h h' ht hz, ?_⟩
  · rwa [← map_sub, (en (I := Om P) (E := E)).norm_map]
  · rwa [← map_sub, (en (I := Om P) (E := E)).norm_map]

/-- Part (d), for two vectors `x`, `y`: an operator `G ∈ 𝒥(E)₁` with `Re ⟨G x_E, y_E⟩ ≥ μ` for the components in `E`
gives an operator in `𝒥(E')₁` with the bound `μ / 4` for `x` and `y`. -/
theorem add_d (ht₁ : 0 ≤ t₁) (ht₁' : t₁ ≤ 1) (ht : 0 < t) (hT : ‖Tn v t‖ ≤ u) {K : ℝ}
    (hK : ∀ G ∈ h.WW 2, ∃ g : Om P → ℂ[X], (∀ p, X ^ 2 ∣ g p) ∧ (∑ p, wt (g p) * ‖h.pr p‖ ≤ K) ∧
      G = ∑ p, aeval S (g p) * h.pr p) {ε μ : ℝ} (hε : 0 < ε) (hu1 : K * (2 * u) ≤ 1)
    (hu2 : K * (2 * u) ≤ μ * ε ^ 2 / 2) {x y : NSp (Om P) E} (hx : ‖x‖ ≤ 1 / ε) (hy : ‖y‖ ≤ 1 / ε)
    (hμ : 0 < μ) (hG : ∃ G ∈ h.WW 2, μ ≤ (inner ℂ y.snd (G x.snd)).re) :
    ∃ G ∈ h'.WW 2, μ / 4 ≤ (inner ℂ y (G x)).re := by
  obtain ⟨G, hG, h1⟩ := hG
  obtain ⟨g, g1, g2, g3⟩ := hK G hG
  have hu0 : 0 ≤ u := (norm_nonneg _).trans hT
  obtain ⟨η, hη⟩ : ∃ η, η = K * (2 * u) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := le_trans (Finset.sum_nonneg fun i _ => mul_nonneg (wt_nonneg _) (norm_nonneg _)) g2
  have hη0 : 0 ≤ η := by
    rw [hη]
    positivity
  rw [← hη] at hu1 hu2
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ p, aeval (Sn S v t₁ t) (g p) * h'.pr p := ⟨_, rfl⟩
  have h2 : ‖A - cj (en (I := Om P)) G‖ ≤ η := by
    rw [hA, g3, hη]
    exact (norm_sum_Sn_sub_le h h' ht₁ ht₁' ht hT g1).trans (mul_le_mul_of_nonneg_right g2 (by positivity))
  have h3 : ‖A‖ ≤ 1 + η := by
    have h4 := norm_le_norm_add_norm_sub (cj (en (I := Om P)) G) A
    have h5 := (norm_cj_le (en (I := Om P) (E := E)) G).trans hG.1
    rw [norm_sub_rev] at h4
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 + η)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  have hcη : c * (1 + η) = 1 := by
    rw [hc]
    exact inv_mul_cancel₀ (by positivity)
  have hc2 : 1 / 2 ≤ c := by
    have h4 := mul_le_mul_of_nonneg_left hu1 hc0.le
    linarith
  have hcn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc0.le]
  refine ⟨(c : ℂ) • A, ⟨?_, fun p => (c : ℂ) • g p, fun p => ?_, ?_⟩, ?_⟩
  · rw [norm_smul, hcn, ← hcη]
    exact mul_le_mul_of_nonneg_left h3 hc0.le
  · change X ^ 2 ∣ (c : ℂ) • g p
    rw [smul_eq_C_mul]
    exact (g1 p).mul_left _
  · rw [hA, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_mul_assoc]
  · have h4 : (inner ℂ y (A x) : ℂ) = inner ℂ y.snd (G x.snd) + inner ℂ y ((A - cj (en (I := Om P)) G) x) := by
      have h5 : (inner ℂ y (cj (en (I := Om P)) G x) : ℂ) = inner ℂ y.snd (G x.snd) := by
        rw [cj_en, ← inner_conj_symm, inner_en, inner_conj_symm]
      rw [_root_.sub_apply, inner_sub_right, h5]
      ring
    have h5 : ‖(inner ℂ y ((A - cj (en (I := Om P)) G) x) : ℂ)‖ ≤ μ / 2 := by
      refine (norm_inner_le_norm _ _).trans ?_
      have h6 := ((A - cj (en (I := Om P)) G).le_of_opNorm_le h2 x).trans (mul_le_mul_of_nonneg_left hx hη0)
      refine (mul_le_mul hy h6 (norm_nonneg _) (by positivity)).trans ?_
      have h7 : 1 / ε * (η * (1 / ε)) = η / ε ^ 2 := by
        field_simp
      rw [h7, div_le_iff₀ (by positivity)]
      linarith
    have h6 := (abs_le.1 (Complex.abs_re_le_norm (inner ℂ y ((A - cj (en (I := Om P)) G) x)))).1
    have h7 : μ / 2 ≤ (inner ℂ y (A x)).re := by
      rw [h4, Complex.add_re]
      linarith
    rw [_root_.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
    have h8 := mul_le_mul hc2 h7 (by positivity) hc0.le
    linarith

end Blocks

end FinInv.CompLat
