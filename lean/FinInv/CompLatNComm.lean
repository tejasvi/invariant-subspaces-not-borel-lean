import FinInv.CompLatNParts

/-!
# Operators that commute with the level

The notation is that of `FinInv/CompLatNSpace.lean`. The results are used for part (e) of Proposition 4.6 of T. S.
Tomar, "Compact lattices of invariant subspaces", version 3, for the level `(W ⊕ W ⊕ E, S')`; see
`FinInv/CompLatNEnd.lean`. Let `D` be an operator of norm at most `1` that commutes with `S'` and with all elements of
`𝒥(E')₁`.

* `coo p j`: the coordinate of `x ∈ E` at `S^j v_p`.
* `exists_restr`: `D` leaves `E` invariant and acts on it as `U = ∑_{q, l < d} c_{q,l} S^l pr_q`, with coefficients that
  are bounded by a constant that depends on `E` only (`IsLevel.exists_coeff_bound`).
* `comm_gen`: `D` maps the generator `(w_q, 0, 0)` to `(c_{q,0} w_q, t₁ c_{q,1} w_q, *)`. This follows from
  `S'² D = D S'²`, since the range of `S'²` is contained in `E`.
* `coeff_H`, `coeff_le`, `coeff_sub_le`: hence `|c_{q,0}| ≤ 1` and `t₁ |c_{q,1}| ≤ 1`, and, because `w_p - w_q` is
  small, `|c_{p,0} - c_{q,0}| ≤ 3 t` and `t₁ |c_{p,1} - c_{q,1}| ≤ 3 t`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 ISP.Base41

section Coord

variable {I : Type} [Fintype I] [DecidableEq I] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : I → E} {d : ℕ} (h : IsLevel S v d)

/-- The coordinate at `S^j v_p`. -/
noncomputable def coo (p : I) (j : ℕ) (hj : j < d) : E →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (h.basis.coord (p, ⟨j, hj⟩))

theorem coo_pow (p q : I) (j l : ℕ) (hj : j < d) : coo h p j hj ((S ^ l) (v q)) = if q = p ∧ l = j then 1 else 0 := by
  by_cases hl : l < d
  · have h1 := h.basis_apply (q, ⟨l, hl⟩)
    change h.basis.coord (p, ⟨j, hj⟩) ((S ^ l) (v q)) = _
    rw [← h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    refine if_congr ?_ rfl rfl
    rw [Prod.mk.injEq, Fin.mk.injEq]
  · rw [pow_apply_eq_zero h.pow (not_lt.1 hl), map_zero, ite_eq_right]
    exact fun h1 => hl (h1.2 ▸ hj)

theorem coo_v (p q : I) (j : ℕ) (hj : j < d) : coo h p j hj (v q) = if q = p ∧ 0 = j then 1 else 0 :=
  coo_pow h p q j 0 hj

theorem coo_Sv (p q : I) (j : ℕ) (hj : j < d) : coo h p j hj (S (v q)) = if q = p ∧ 1 = j then 1 else 0 := by
  have h1 := coo_pow h p q j 1 hj
  rwa [pow_one] at h1

theorem coo_SS (p : I) (j : ℕ) (hj : j < d) (hj2 : j < 2) (x : E) : coo h p j hj (S (S x)) = 0 := by
  have h1 : (coo h p j hj).comp (S * S) = 0 := h.hom_ext fun q l _ => by
    change coo h p j hj (S (S ((S ^ l) (v q)))) = 0
    rw [← pow_succ_apply, ← pow_succ_apply, coo_pow, ite_eq_right]
    omega
  exact DFunLike.congr_fun h1 x

end Coord

section Comm

variable {I : Type} [Fintype I] [DecidableEq I] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : I → E} {t₁ t : ℝ} {d : ℕ} (h : IsLevel S v d)
  (h' : IsLevel (Sn S v t₁ t) (fun i => mk (bw t i) 0 0) (d + 2)) (ht₁ : t₁ ≠ 0) (ht : 0 < t)

/-- An element of `𝒥(E')₁`. -/
theorem sq_pr_mem (i : I) : ∃ c : ℂ, c ≠ 0 ∧ c • (Sn S v t₁ t ^ 2 * h'.pr i) ∈ h'.WW 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = Sn S v t₁ t ^ 2 * h'.pr i := ⟨_, rfl⟩
  have h0 : 0 < 1 + ‖A‖ := by positivity
  refine ⟨(((1 + ‖A‖)⁻¹ : ℝ) : ℂ), Complex.ofReal_ne_zero.2 (inv_pos.2 h0).ne', ?_, fun j => if j = i then
    C (((1 + ‖A‖)⁻¹ : ℝ) : ℂ) * X ^ 2 else 0, fun j => ?_, ?_⟩
  · rw [← hA, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 h0).le, inv_mul_le_iff₀ h0]
    linarith
  · dsimp only
    split_ifs
    · exact dvd_mul_left _ _
    · exact dvd_zero _
  · rw [Finset.sum_eq_single i]
    · dsimp only
      rw [ite_eq_left rfl, map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_mul_assoc]
    · intro j _ hj
      dsimp only
      rw [ite_eq_right hj, map_zero, zero_mul]
    · exact fun hi => absurd (Finset.mem_univ i) hi

variable {D : NSp I E →L[ℂ] NSp I E} (hDS : D * Sn S v t₁ t = Sn S v t₁ t * D)
  (hDJ : ∀ G ∈ h'.WW 2, D * G = G * D)

include hDJ in
theorem comm_sq (i : I) (y : NSp I E) : D (Sn S v t₁ t (Sn S v t₁ t (h'.pr i y))) =
    Sn S v t₁ t (Sn S v t₁ t (h'.pr i (D y))) := by
  obtain ⟨c, hc, h1⟩ := sq_pr_mem h' i
  have h2 := DFunLike.congr_fun (hDJ _ h1) y
  have h3 : D (c • (Sn S v t₁ t (Sn S v t₁ t (h'.pr i y)))) = c • (Sn S v t₁ t (Sn S v t₁ t (h'.pr i (D y)))) := h2
  rw [map_smul] at h3
  exact smul_right_injective _ hc h3

/-- The powers of `S` in `E` are values of `S'²`. -/
theorem en_pow_eq (ht₁ : t₁ ≠ 0) (ht : 0 < t) (l : ℕ) (q : I) : ∃ y, h'.pr q y = y ∧
    en ((S ^ l) (v q)) = ((t₁ : ℂ) * (t : ℂ) ^ 2)⁻¹ • Sn S v t₁ t (Sn S v t₁ t y) := by
  have h0 : ((t₁ : ℂ) * (t : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 ht₁) (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 ht.ne'))
  refine ⟨(Sn S v t₁ t ^ l) (mk (bw t q) 0 0), ?_, ?_⟩
  · have h1 := h'.pr_pow q q l
    rwa [ite_eq_left rfl] at h1
  · have h1 : Sn S v t₁ t (Sn S v t₁ t (mk (bw t q) 0 0)) = ((t₁ : ℂ) * (t : ℂ) ^ 2) • en (v q) := by
      rw [Sn_Sn]
      change en (((t₁ : ℂ) • Tn v t (bw t q) + S (Tn v t 0)) + S (S 0)) = _
      rw [map_zero, map_zero, map_zero, add_zero, add_zero, Tn_bw v t ht, smul_smul, map_smul]
    have h2 : Sn S v t₁ t (Sn S v t₁ t ((Sn S v t₁ t ^ l) (mk (bw t q) 0 0))) =
        (Sn S v t₁ t ^ l) (Sn S v t₁ t (Sn S v t₁ t (mk (bw t q) 0 0))) := by
      rw [← pow_succ_apply, ← pow_succ_apply, show l + 1 + 1 = l + 2 from rfl, pow_add_apply, pow_succ_apply _ 1,
        pow_one]
    rw [h2, h1, map_smul, inv_smul_smul₀ h0, Sn_pow_en]

include h hDS hDJ ht₁ ht in
/-- **The restriction to `E`.** -/
theorem exists_restr (hD : ‖D‖ ≤ 1) : ∃ U ∈ h.WW 0, ∀ x, D (en x) = en (U x) := by
  obtain ⟨U, hU⟩ : ∃ U : E →L[ℂ] E, U = iadj (en (I := I) (E := E)) ∘L D ∘L
    (en (I := I) (E := E)).toContinuousLinearMap := ⟨_, rfl⟩
  have hU' : ∀ x, U x = (D (en x)).snd := fun x => by
    rw [hU]
    exact iadj_en _
  -- the values on the basis
  have h1 : ∀ q l, D (en ((S ^ l) (v q))) = en (U ((S ^ l) (v q))) ∧ h.pr q (U ((S ^ l) (v q))) = U ((S ^ l) (v q)) :=
    fun q l => by
      obtain ⟨y, hy, h2⟩ := en_pow_eq h' ht₁ ht l q
      obtain ⟨w, hw⟩ : ∃ w : E, D (en ((S ^ l) (v q))) = en w ∧ h.pr q w = w := by
        rw [h2, map_smul, ← hy, comm_sq h' hDJ]
        obtain ⟨z, hz⟩ : ∃ z : E, Sn S v t₁ t (Sn S v t₁ t (h'.pr q (D y))) = en z := ⟨_, Sn_Sn _ _ _ _ _⟩
        have h3 : h.pr q z = z := by
          have h4 : h'.pr q (en z) = en z := by
            have h5 : ∀ y, h'.pr q (Sn S v t₁ t y) = Sn S v t₁ t (h'.pr q y) := fun y =>
              (DFunLike.congr_fun (h'.pr_comm q) y).symm
            rw [← hz, h5, h5, h'.pr_idem]
          rw [pr_en h h' ht] at h4
          exact (en (I := I) (E := E)).injective h4
        refine ⟨((t₁ : ℂ) * (t : ℂ) ^ 2)⁻¹ • z, ?_, ?_⟩
        · rw [hz, map_smul]
        · rw [map_smul, h3]
      have h3 : U ((S ^ l) (v q)) = w := by
        rw [hU', hw.1]
        rfl
      rw [h3]
      exact hw
  have h2 : ∀ x, D (en x) = en (U x) := fun x => by
    have h3 : D ∘L (en (I := I) (E := E)).toContinuousLinearMap = (en (I := I) (E := E)).toContinuousLinearMap ∘L U :=
      h.hom_ext fun q l _ => (h1 q l).1
    exact DFunLike.congr_fun h3 x
  have h3 : ∀ x, U (S x) = S (U x) := fun x => by
    refine (en (I := I) (E := E)).injective ?_
    have h4 : D (Sn S v t₁ t (en x)) = Sn S v t₁ t (D (en x)) := DFunLike.congr_fun hDS (en x)
    rwa [Sn_en, h2, h2, Sn_en] at h4
  have h4 : ∀ l x, U ((S ^ l) x) = (S ^ l) (U x) := fun l => by
    induction l with
    | zero => exact fun _ => rfl
    | succ l ih => exact fun x => by rw [pow_succ_apply, h3, ih, pow_succ_apply]
  choose f hf using fun q => h.exists_aeval q (U (v q))
  refine ⟨U, ⟨?_, f, fun q => ?_, ?_⟩, h2⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [hU', one_mul]
    have h5 := D.le_of_opNorm_le hD (en x)
    rw [one_mul, (en (I := I) (E := E)).norm_map] at h5
    exact (norm_parts_le _).2.2.trans h5
  · rw [pow_zero]
    exact one_dvd _
  · refine h.hom_ext fun q l _ => ?_
    rw [h4, sum_apply, Finset.sum_eq_single q]
    · have h5 : (S ^ l) (aeval S (f q) (v q)) = aeval S (f q) ((S ^ l) (v q)) := by
        rw [← aeval_X_pow_apply, ← aeval_mul_apply, mul_comm, aeval_mul_apply, aeval_X_pow_apply]
      have h6 := (h1 q 0).2
      rw [clm_mul_apply, h.pr_pow, ite_eq_left rfl, ← h5, hf q]
      exact congrArg _ h6.symm
    · intro p _ hp
      rw [clm_mul_apply, h.pr_pow, ite_eq_right hp.symm, map_zero]
    · exact fun hq => absurd (Finset.mem_univ q) hq

variable {U : E →L[ℂ] E} (hU : ∀ x, D (en x) = en (U x)) {τ : I → ℕ → ℂ}
  (hτ : U = ∑ i, ∑ l ∈ Finset.range d, τ i l • (S ^ l * h.pr i))

include hτ in
theorem coo_U (q p : I) (j : ℕ) (hj : j < d) : coo h p j hj (U (v q)) = if q = p then τ q j else 0 := by
  have h1 : U (v q) = ∑ l ∈ Finset.range d, τ q l • (S ^ l) (v q) := by
    rw [hτ, sum_apply, Finset.sum_eq_single q]
    · rw [sum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [_root_.smul_apply, clm_mul_apply, h.pr_v, ite_eq_left rfl]
    · intro i _ hi
      rw [sum_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [_root_.smul_apply, clm_mul_apply, h.pr_v, ite_eq_right hi.symm, map_zero, smul_zero]
    · exact fun hq => absurd (Finset.mem_univ q) hq
  rw [h1, map_sum, Finset.sum_eq_single j]
  · rw [map_smul, coo_pow, smul_eq_mul]
    by_cases hq : q = p
    · rw [ite_eq_left ⟨hq, rfl⟩, ite_eq_left hq, mul_one]
    · rw [ite_eq_right fun h => hq h.1, ite_eq_right hq, mul_zero]
  · intro l _ hl
    rw [map_smul, coo_pow, ite_eq_right fun h => hl h.2, smul_zero]
  · exact fun hj' => absurd (Finset.mem_range.2 hj) hj'

include h hDS hU hτ ht₁ ht in
/-- **The generators.** -/
theorem comm_gen (hd : 2 ≤ d) (q : I) : (D (mk (bw t q) 0 0)).fst.fst = τ q 0 • bw t q ∧
    (D (mk (bw t q) 0 0)).fst.snd = ((t₁ : ℂ) * τ q 1) • bw t q := by
  have ht₁' : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht₁
  have ht' : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 ht.ne')
  obtain ⟨z, hz⟩ : ∃ z, z = D (mk (bw t q) 0 0) := ⟨_, rfl⟩
  rw [← hz]
  have hDS' : ∀ y, D (Sn S v t₁ t y) = Sn S v t₁ t (D y) := fun y => DFunLike.congr_fun hDS y
  have h1 : ((t₁ : ℂ) * (t : ℂ) ^ 2) • U (v q) =
      ((t₁ : ℂ) • Tn v t z.fst.fst + S (Tn v t z.fst.snd)) + S (S z.snd) := by
    refine (en (I := I) (E := E)).injective ?_
    rw [← Sn_Sn, hz, ← hDS', ← hDS', map_smul, ← hU, ← map_smul]
    congr 1
    rw [Sn_Sn]
    change _ = en (((t₁ : ℂ) • Tn v t (bw t q) + S (Tn v t 0)) + S (S 0))
    rw [map_zero, map_zero, map_zero, add_zero, add_zero, Tn_bw v t ht, smul_smul, map_smul]
  -- the coordinates of the values of `T`
  have h2 : ∀ (a : NW I) (p : I) (j : ℕ) (hj : j < d), coo h p j hj (Tn v t a) =
      if 0 = j then cf t p a * (t : ℂ) ^ 2 else 0 := fun a p j hj => by
    rw [Tn_apply, map_sum, Finset.sum_eq_single p]
    · rw [map_smul, coo_v, smul_eq_mul]
      by_cases h0 : 0 = j
      · rw [ite_eq_left ⟨rfl, h0⟩, ite_eq_left h0, mul_one]
      · rw [ite_eq_right fun h => h0 h.2, ite_eq_right h0, mul_zero]
    · intro i _ hi
      rw [map_smul, coo_v, ite_eq_right fun h => hi h.1, smul_zero]
    · exact fun hp => absurd (Finset.mem_univ p) hp
  have h3 : ∀ (a : NW I) (p : I) (j : ℕ) (hj : j < d), coo h p j hj (S (Tn v t a)) =
      if 1 = j then cf t p a * (t : ℂ) ^ 2 else 0 := fun a p j hj => by
    rw [Tn_apply, map_sum, map_sum, Finset.sum_eq_single p]
    · rw [map_smul, map_smul, coo_Sv, smul_eq_mul]
      by_cases h0 : 1 = j
      · rw [ite_eq_left ⟨rfl, h0⟩, ite_eq_left h0, mul_one]
      · rw [ite_eq_right fun h => h0 h.2, ite_eq_right h0, mul_zero]
    · intro i _ hi
      rw [map_smul, map_smul, coo_Sv, ite_eq_right fun h => hi h.1, smul_zero]
    · exact fun hp => absurd (Finset.mem_univ p) hp
  have h4 : ∀ p, cf t p z.fst.fst = if q = p then τ q 0 else 0 := fun p => by
    have h5 := congrArg (coo h p 0 (by omega)) h1
    rw [map_smul, map_add, map_add, map_smul, coo_U h hτ, h2, h3, coo_SS h p 0 _ (by omega), ite_eq_left rfl,
      ite_eq_right one_ne_zero, add_zero, add_zero, smul_eq_mul, smul_eq_mul] at h5
    have h6 : ((t₁ : ℂ) * (t : ℂ) ^ 2) * cf t p z.fst.fst = ((t₁ : ℂ) * (t : ℂ) ^ 2) * if q = p then τ q 0 else 0 := by
      rw [h5]
      ring
    exact mul_left_cancel₀ (mul_ne_zero ht₁' ht') h6
  have h5 : ∀ p, cf t p z.fst.snd = if q = p then (t₁ : ℂ) * τ q 1 else 0 := fun p => by
    have h5 := congrArg (coo h p 1 (by omega)) h1
    rw [map_smul, map_add, map_add, map_smul, coo_U h hτ, h2, h3, coo_SS h p 1 _ (by omega), ite_eq_left rfl,
      ite_eq_right zero_ne_one, smul_zero, zero_add, add_zero, smul_eq_mul] at h5
    have h6 : (t : ℂ) ^ 2 * cf t p z.fst.snd = (t : ℂ) ^ 2 * if q = p then (t₁ : ℂ) * τ q 1 else 0 := by
      split_ifs at h5 ⊢
      · linear_combination -h5
      · linear_combination -h5
    exact mul_left_cancel₀ ht' h6
  have h6 : ∀ (a : NW I) (c : ℂ), (∀ p, cf t p a = if q = p then c else 0) → a = c • bw t q := fun a c ha => by
    rw [← sum_cf_bw ht a, Finset.sum_eq_single q]
    · rw [ha, ite_eq_left rfl]
    · intro p _ hp
      rw [ha, ite_eq_right hp.symm, zero_smul]
    · exact fun hq => absurd (Finset.mem_univ q) hq
  exact ⟨h6 _ _ h4, h6 _ _ h5⟩

include h h' hDS hU hτ ht₁ ht in
/-- The part in `W ⊕ W` of the value of `D` at `(α w_q, β w_q, 0)`. -/
theorem comm_two (hd : 2 ≤ d) (q : I) (α β : ℂ) :
    (D (mk (α • bw t q) (β • bw t q) 0)).fst.fst = (τ q 0 * α) • bw t q ∧
      (D (mk (α • bw t q) (β • bw t q) 0)).fst.snd = ((t₁ : ℂ) * τ q 1 * α + τ q 0 * β) • bw t q := by
  have ht₁' : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht₁
  obtain ⟨h1, h2⟩ := comm_gen h ht₁ ht hDS hU hτ hd q
  obtain ⟨z, hz⟩ : ∃ z, z = D (mk (bw t q) 0 0) := ⟨_, rfl⟩
  rw [← hz] at h1 h2
  have h3 : D (mk 0 (bw t q) 0) = (t₁ : ℂ)⁻¹ • Sn S v t₁ t z := by
    have h4 : D (Sn S v t₁ t (mk (bw t q) 0 0)) = Sn S v t₁ t (D (mk (bw t q) 0 0)) := DFunLike.congr_fun hDS _
    rw [Sn_mk, map_zero, map_zero, add_zero, ← hz] at h4
    rw [← h4, ← map_smul, mk_smul, smul_zero, smul_zero, inv_smul_smul₀ ht₁']
  have h4 : (mk (α • bw t q) (β • bw t q) 0 : NSp I E) = α • mk (bw t q) 0 0 + β • mk 0 (bw t q) 0 := by
    rw [mk_smul, mk_smul, mk_add]
    simp only [smul_zero, add_zero, zero_add]
  rw [h4, map_add, map_smul, map_smul, h3, ← hz]
  constructor
  · change α • z.fst.fst + β • (t₁ : ℂ)⁻¹ • (0 : NW I) = _
    rw [h1, smul_zero, smul_zero, add_zero, smul_smul, mul_comm]
  · change α • z.fst.snd + β • (t₁ : ℂ)⁻¹ • ((t₁ : ℂ) • z.fst.fst) = _
    rw [h2, h1, inv_smul_smul₀ ht₁', smul_smul, smul_smul, ← add_smul]
    congr 1
    ring

theorem norm_sq_parts_le (y : NSp I E) : ‖y.fst.fst‖ ^ 2 + ‖y.fst.snd‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have h1 := norm_sq_mk y.fst.fst y.fst.snd y.snd
  rw [mk_eta] at h1
  have h2 := sq_nonneg ‖y.snd‖
  linarith

theorem bw_apply_ne {p q : I} (hpq : q ≠ p) : (bw t p : NW I) q = 1 := by
  change (if q = p then (t : ℂ) else 0) + 1 = 1
  rw [ite_eq_right hpq, zero_add]

theorem bw_apply_self (p : I) : (bw t p : NW I) p = t + 1 := by
  change (if p = p then (t : ℂ) else 0) + 1 = t + 1
  rw [ite_eq_left rfl]

theorem norm_bw_pos (ht : 0 < t) (p : I) : 0 < ‖(bw t p : NW I)‖ := norm_pos_iff.2 fun h0 => by
  have h1 := cf_bw ht p p
  rw [h0, map_zero, ite_eq_left rfl] at h1
  exact zero_ne_one h1

theorem norm_bw_sub_le (ht : 0 < t) (p q : I) : ‖(bw t p : NW I) - bw t q‖ ≤ 2 * t := by
  refine (norm_piLp_le _).trans ?_
  have h1 : ∀ j ∈ Finset.univ, ‖((bw t p : NW I) - bw t q) j‖ ≤ (if j = p then t else 0) + if j = q then t else 0 :=
    fun j _ => by
      change ‖((if j = p then (t : ℂ) else 0) + 1) - ((if j = q then (t : ℂ) else 0) + 1)‖ ≤ _
      rw [add_sub_add_right_eq_sub]
      have h2 : ∀ i, ‖(if j = i then (t : ℂ) else 0)‖ = if j = i then t else 0 := fun i => by
        split_ifs
        · rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
        · exact norm_zero
      rw [← h2 p, ← h2 q]
      exact norm_sub_le _ _
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p, Finset.sum_ite_eq' Finset.univ q,
    ite_eq_left (Finset.mem_univ p), ite_eq_left (Finset.mem_univ q)]
  ring

include h h' hDS hU hτ ht₁ ht in
/-- The operators `H_q` on `ℂ²` have norm at most `1`. -/
theorem coeff_H (hD : ‖D‖ ≤ 1) (hd : 2 ≤ d) (q : I) (α β : ℂ) :
    ‖τ q 0 * α‖ ^ 2 + ‖(t₁ : ℂ) * τ q 1 * α + τ q 0 * β‖ ^ 2 ≤ ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := comm_two h h' ht₁ ht hDS hU hτ hd q α β
  have h3 := norm_sq_parts_le (D (mk (α • bw t q) (β • bw t q) 0))
  have h4 := D.le_of_opNorm_le hD (mk (α • bw t q) (β • bw t q) 0)
  rw [one_mul] at h4
  have h5 := h3.trans (pow_le_pow_left₀ (norm_nonneg _) h4 2)
  rw [h1, h2, norm_sq_mk, norm_zero, norm_smul, norm_smul, norm_smul, norm_smul, mul_pow, mul_pow, mul_pow, mul_pow,
    zero_pow two_ne_zero, add_zero, ← add_mul, ← add_mul] at h5
  exact le_of_mul_le_mul_right h5 (pow_pos (norm_bw_pos ht q) 2)

include h h' hDS hU hτ ht₁ ht in
theorem coeff_le (hD : ‖D‖ ≤ 1) (hd : 2 ≤ d) (q : I) : ‖τ q 0‖ ≤ 1 ∧ ‖(t₁ : ℂ) * τ q 1‖ ≤ 1 := by
  have h1 := coeff_H h h' ht₁ ht hDS hU hτ hD hd q 1 0
  rw [mul_one, mul_one, mul_zero, add_zero, norm_one, norm_zero, one_pow, zero_pow two_ne_zero, add_zero] at h1
  have h2 := sq_nonneg ‖τ q 0‖
  have h3 := sq_nonneg ‖(t₁ : ℂ) * τ q 1‖
  exact ⟨(pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith),
    (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)⟩

/-- Coefficients of two of the vectors `w_i`. -/
theorem coeff_aux (ht : 0 < t) {p q : I} (hpq : p ≠ q) {a b : ℂ} (ha : ‖a‖ ≤ 1)
    (hab : ‖a • (bw t p : NW I) - b • bw t q‖ ≤ 2 * t) : ‖a - b‖ ≤ 3 * t := by
  have h1 := (PiLp.norm_apply_le (a • (bw t p : NW I) - b • bw t q) p).trans hab
  have h2 : (a • (bw t p : NW I) - b • bw t q) p = a * (t + 1) - b * 1 := by
    rw [← bw_apply_self (t := t) p, ← bw_apply_ne (t := t) hpq]
    rfl
  rw [h2] at h1
  have h3 : a - b = (a * (t + 1) - b * 1) - a * t := by ring
  have h4 : ‖a * (t : ℂ)‖ ≤ t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact mul_le_of_le_one_left ht.le ha
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  linarith

include h h' hDS hU hτ ht₁ ht in
/-- **The first two coefficients** hardly depend on the block. -/
theorem coeff_sub_le (hD : ‖D‖ ≤ 1) (hd : 2 ≤ d) (p q : I) :
    ‖τ p 0 - τ q 0‖ ≤ 3 * t ∧ ‖(t₁ : ℂ) * τ p 1 - (t₁ : ℂ) * τ q 1‖ ≤ 3 * t := by
  by_cases hpq : p = q
  · rw [hpq, sub_self, sub_self, norm_zero]
    exact ⟨by positivity, by positivity⟩
  obtain ⟨h1, h2⟩ := coeff_le h h' ht₁ ht hDS hU hτ hD hd p
  obtain ⟨h3, h4⟩ := comm_gen h ht₁ ht hDS hU hτ hd p
  obtain ⟨h5, h6⟩ := comm_gen h ht₁ ht hDS hU hτ hd q
  have h7 : ‖D (mk (bw t p) 0 0) - D (mk (bw t q) 0 0)‖ ≤ 2 * t := by
    have h8 : (mk (bw t p) 0 0 : NSp I E) - mk (bw t q) 0 0 = mk (bw t p - bw t q) 0 0 := by
      rw [sub_eq_iff_eq_add, mk_add, sub_add_cancel, add_zero, add_zero]
    rw [← map_sub, h8]
    have h9 := D.le_of_opNorm_le hD (mk (bw t p - bw t q) 0 0)
    rw [one_mul] at h9
    refine h9.trans ((norm_mk_le _ _ _).trans ?_)
    rw [norm_zero, norm_zero, add_zero, add_zero]
    exact norm_bw_sub_le ht p q
  obtain ⟨h8, h9, -⟩ := norm_parts_le (D (mk (bw t p) 0 0) - D (mk (bw t q) 0 0))
  refine ⟨coeff_aux ht hpq h1 ?_, coeff_aux ht hpq h2 ?_⟩
  · rw [← h3, ← h5]
    exact h8.trans h7
  · rw [← h4, ← h6]
    exact h9.trans h7

end Comm

end FinInv.CompLat
