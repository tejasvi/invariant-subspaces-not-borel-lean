import FinInv.CompLatNext
import FinInv.Base0J

/-!
# A level with an additional summand

Let `(E, S)` be a level with the blocks `i ∈ I` of dimension `d` and generators `v_i` (`IsLevel`). In the proof of
Proposition 4.6 of T. S. Tomar, "Compact lattices of invariant subspaces", version 3, a space `N` is added that
contributes two dimensions to each block. It is used for part (e), on operators that commute with the level. Here `N` is
`W ⊕ W` with `W = ℂ^I`, and it does not have the norm of the paper. Let `t > 0` and `w_i = t δ_i + ∑_j δ_j ∈ W`
(`bw t i`). These vectors are a basis of `W`, and `w_i - w_j = t (δ_i - δ_j)` is small if `t` is small.

* `cf t i`: the coordinates for the basis `w_i`; `|cf t i ν| ≤ 2 ‖ν‖ / t`.
* `Tn t v`: the map `W → E` with `w_i ↦ t² v_i`; its norm is at most `t · 2 ∑ ‖v_i‖` (`norm_Tn_le`).
* `Sn t₁ t S v`: the operator `(ν⁰, ν¹, x) ↦ (0, t₁ ν⁰, T ν¹ + S x)` on `NSp I E = W ⊕ W ⊕ E`.
* `Sn_level`: it is a level with the generators `(w_i, 0, 0)` and blocks of dimension `d + 2`; `pr_Sn`: its projections.
* `Sn_aeval`: for `q = r z²` one has `q(S') (ν⁰, ν¹, x) = q(S) x + r(S) (t₁ T ν⁰ + S T ν¹)`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 ISP.Base41

section Space

variable {I : Type} [Fintype I] [DecidableEq I] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- The space `W = ℂ^I`. -/
abbrev NW (I : Type) [Fintype I] : Type := PiLp 2 fun _ : I => ℂ

/-- The space `W ⊕ W ⊕ E`. -/
abbrev NSp (I E : Type) [Fintype I] [NormedAddCommGroup E] : Type := WithLp 2 (WithLp 2 (NW I × NW I) × E)

/-- The element `(ν⁰, ν¹, x)`. -/
def mk (a b : NW I) (x : E) : NSp I E := WithLp.toLp 2 (WithLp.toLp 2 (a, b), x)

theorem mk_eta (y : NSp I E) : mk y.fst.fst y.fst.snd y.snd = y := rfl

theorem mk_add (a b a' b' : NW I) (x x' : E) : mk a b x + mk a' b' x' = mk (a + a') (b + b') (x + x') := rfl

theorem mk_smul (c : ℂ) (a b : NW I) (x : E) : c • mk a b x = mk (c • a) (c • b) (c • x) := rfl

theorem norm_sq_mk (a b : NW I) (x : E) : ‖mk a b x‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖x‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg (· + ‖x‖ ^ 2) (WithLp.prod_norm_sq_eq_of_L2 _)

theorem inner_mk (a b a' b' : NW I) (x x' : E) :
    inner ℂ (mk a b x) (mk a' b' x') = inner ℂ a a' + inner ℂ b b' + inner ℂ x x' := rfl

theorem norm_mk_le (a b : NW I) (x : E) : ‖mk a b x‖ ≤ ‖a‖ + ‖b‖ + ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_sq_mk]
  have h1 := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  have h2 := mul_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)) (norm_nonneg x)
  linarith

theorem norm_parts_le (y : NSp I E) : ‖y.fst.fst‖ ≤ ‖y‖ ∧ ‖y.fst.snd‖ ≤ ‖y‖ ∧ ‖y.snd‖ ≤ ‖y‖ := by
  have h1 := norm_sq_mk y.fst.fst y.fst.snd y.snd
  rw [mk_eta] at h1
  have h2 := sq_nonneg ‖y.fst.fst‖
  have h3 := sq_nonneg ‖y.fst.snd‖
  have h4 := sq_nonneg ‖y.snd‖
  exact ⟨(pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith),
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith),
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)⟩

/-- The inclusion of `E`. -/
noncomputable def en : E →ₗᵢ[ℂ] NSp I E where
  toFun x := mk 0 0 x
  map_add' x y := by rw [mk_add, add_zero]
  map_smul' c x := by rw [RingHom.id_apply, mk_smul, smul_zero]
  norm_map' x := by
    change ‖mk 0 0 x‖ = ‖x‖
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_mk, norm_zero]
    ring

theorem en_apply (x : E) : en (I := I) x = mk 0 0 x := rfl

theorem iadj_en (y : NSp I E) : iadj (en (I := I) (E := E)) y = y.snd := ext_inner_left ℂ fun x => by
  rw [inner_iadj, en_apply, ← mk_eta y, inner_mk, inner_zero_left, inner_zero_left, zero_add, zero_add]
  rfl

/-! ### The basis of `W` -/

/-- The vector `w_i = t δ_i + ∑_j δ_j`. -/
noncomputable def bw (t : ℝ) (i : I) : NW I := WithLp.toLp 2 fun j => (if j = i then (t : ℂ) else 0) + 1

/-- The coordinates for the basis `w_i`. -/
noncomputable def cf (t : ℝ) (i : I) : NW I →ₗ[ℂ] ℂ where
  toFun ν := (t : ℂ)⁻¹ * (ν i - ((t : ℂ) + Fintype.card I)⁻¹ * ∑ j, ν j)
  map_add' ν μ := by
    simp only [PiLp.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c ν := by
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]
    ring

theorem cf_apply (t : ℝ) (i : I) (ν : NW I) :
    cf t i ν = (t : ℂ)⁻¹ * (ν i - ((t : ℂ) + Fintype.card I)⁻¹ * ∑ j, ν j) := rfl

theorem t_add_ne {t : ℝ} (ht : 0 < t) : (t : ℂ) + Fintype.card I ≠ 0 := by
  have h1 : (t : ℂ) + Fintype.card I = ((t + Fintype.card I : ℝ) : ℂ) := by push_cast; rfl
  rw [h1]
  exact Complex.ofReal_ne_zero.2 (by positivity)

theorem cf_bw {t : ℝ} (ht : 0 < t) (i j : I) : cf t i (bw t j) = if j = i then 1 else 0 := by
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have h1 : ∑ k, (bw t j : NW I) k = (t : ℂ) + Fintype.card I := by
    change ∑ k, ((if k = j then (t : ℂ) else 0) + 1) = _
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [cf_apply, h1, inv_mul_cancel₀ (t_add_ne ht)]
  change (t : ℂ)⁻¹ * ((if i = j then (t : ℂ) else 0) + 1 - 1) = _
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h.symm, add_sub_cancel_right, inv_mul_cancel₀ h0]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_add, sub_self, mul_zero]

theorem sum_cf_bw {t : ℝ} (ht : 0 < t) (ν : NW I) : ∑ i, cf t i ν • bw t i = ν := by
  have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  refine piLp_ext fun k => ?_
  have h1 : (∑ i, cf t i ν • bw t i) k = ∑ i, cf t i ν * ((if k = i then (t : ℂ) else 0) + 1) := by
    rw [piLp_sum_apply]
    rfl
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ j, ν j := ⟨_, rfl⟩
  have h2 : ∑ i, cf t i ν = ((t : ℂ) + Fintype.card I)⁻¹ * s := by
    simp only [cf_apply]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hs]
    have h3 := t_add_ne (I := I) ht
    field_simp
    ring
  rw [h1]
  simp only [mul_add, mul_one, mul_ite, mul_zero]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ k, ite_eq_left (Finset.mem_univ k), h2, cf_apply, ← hs]
  field_simp
  ring

theorem norm_cf_le {t : ℝ} (ht : 0 < t) (i : I) (ν : NW I) : ‖cf t i ν‖ ≤ 2 * ‖ν‖ / t := by
  have h1 : ∀ j, ‖ν j‖ ≤ ‖ν‖ := fun j => PiLp.norm_apply_le ν j
  have h2 : ‖∑ j, ν j‖ ≤ Fintype.card I * ‖ν‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : ‖((t : ℂ) + Fintype.card I)⁻¹ * ∑ j, ν j‖ ≤ ‖ν‖ := by
    have h4 : ‖(t : ℂ) + Fintype.card I‖ = t + Fintype.card I := by
      have h5 : (t : ℂ) + Fintype.card I = ((t + Fintype.card I : ℝ) : ℂ) := by push_cast; rfl
      rw [h5, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, norm_inv, h4, inv_mul_le_iff₀ (by positivity)]
    refine h2.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [cf_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans ?_) ht.le
  linarith [h1 i]

/-! ### The operator -/

variable (S : E →L[ℂ] E) (v : I → E) (t₁ t : ℝ)

/-- The map `W → E` with `w_i ↦ t² v_i`. -/
noncomputable def Tn : NW I →L[ℂ] E := LinearMap.toContinuousLinearMap
  { toFun := fun ν => ∑ i, (cf t i ν * (t : ℂ) ^ 2) • v i
    map_add' := fun ν μ => by simp only [map_add, add_mul, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c ν => by
      simp only [map_smul, smul_eq_mul, mul_assoc, mul_smul, Finset.smul_sum, RingHom.id_apply] }

theorem Tn_apply (ν : NW I) : Tn v t ν = ∑ i, (cf t i ν * (t : ℂ) ^ 2) • v i := rfl

theorem Tn_bw (ht : 0 < t) (i : I) : Tn v t (bw t i) = (t : ℂ) ^ 2 • v i := by
  rw [Tn_apply, Finset.sum_eq_single i]
  · rw [cf_bw ht, ite_eq_left rfl, one_mul]
  · intro j _ hj
    rw [cf_bw ht, ite_eq_right hj.symm, zero_mul, zero_smul]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem norm_Tn_le (ht : 0 < t) : ‖Tn v t‖ ≤ (2 * ∑ i, ‖v i‖) * t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ν => ?_
  rw [Tn_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i => 2 * ‖ν‖ * t * ‖v i‖) fun i _ => ?_).trans
    (le_of_eq ?_))
  · rw [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (mul_le_mul_of_nonneg_right (norm_cf_le ht i ν) (by positivity)).trans (le_of_eq ?_)
    field_simp
  · rw [← Finset.mul_sum]
    ring

/-- The operator `(ν⁰, ν¹, x) ↦ (0, t₁ ν⁰, T ν¹ + S x)`. -/
noncomputable def Sn : NSp I E →L[ℂ] NSp I E := LinearMap.toContinuousLinearMap
  { toFun := fun y => mk 0 ((t₁ : ℂ) • y.fst.fst) (Tn v t y.fst.snd + S y.snd)
    map_add' := fun y z => by
      rw [mk_add, add_zero]
      change mk 0 ((t₁ : ℂ) • (y.fst.fst + z.fst.fst)) (Tn v t (y.fst.snd + z.fst.snd) + S (y.snd + z.snd)) = _
      rw [smul_add, map_add, map_add]
      congr 1
      abel
    map_smul' := fun c y => by
      rw [RingHom.id_apply, mk_smul, smul_zero]
      change mk 0 ((t₁ : ℂ) • (c • y.fst.fst)) (Tn v t (c • y.fst.snd) + S (c • y.snd)) = _
      rw [map_smul, map_smul, smul_add, smul_comm (t₁ : ℂ) c] }

theorem Sn_mk (a b : NW I) (x : E) : Sn S v t₁ t (mk a b x) = mk 0 ((t₁ : ℂ) • a) (Tn v t b + S x) := rfl

theorem Sn_en (x : E) : Sn S v t₁ t (en x) = en (S x) := by
  rw [en_apply, Sn_mk, map_zero, smul_zero, zero_add]
  rfl

/-- `S'²` has its range in `E`. -/
theorem Sn_Sn (y : NSp I E) : Sn S v t₁ t (Sn S v t₁ t y) =
    en (((t₁ : ℂ) • Tn v t y.fst.fst + S (Tn v t y.fst.snd)) + S (S y.snd)) := by
  rw [← mk_eta y, Sn_mk, Sn_mk, smul_zero, map_smul, map_add, ← add_assoc]
  rfl

theorem Sn_pow_en (l : ℕ) (x : E) : (Sn S v t₁ t ^ l) (en x) = en ((S ^ l) x) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [pow_succ_apply, ih, Sn_en, pow_succ_apply]

theorem aeval_Sn_en (q : ℂ[X]) (x : E) : aeval (Sn S v t₁ t) q (en x) = en (aeval S q x) :=
  (aeval_intertwine (en (I := I) (E := E)).toContinuousLinearMap (fun x => (Sn_en S v t₁ t x).symm) q x).symm

/-- **The polynomials divisible by `z²`.** -/
theorem Sn_aeval (r : ℂ[X]) (y : NSp I E) : aeval (Sn S v t₁ t) (r * X ^ 2) y =
    en (aeval S (r * X ^ 2) y.snd + aeval S r ((t₁ : ℂ) • Tn v t y.fst.fst + S (Tn v t y.fst.snd))) := by
  rw [aeval_mul_apply, aeval_X_pow_apply, pow_succ_apply, pow_one, Sn_Sn, aeval_Sn_en, aeval_mul_apply,
    aeval_X_pow_apply, pow_succ_apply, pow_one, map_add, add_comm]

/-! ### The level -/

variable {S v} {d : ℕ} (h : IsLevel S v d) {t₁ t}
include h

theorem Sn_level (ht₁ : t₁ ≠ 0) (ht : 0 < t) (hn : ‖Sn S v t₁ t‖ < 1) :
    IsLevel (Sn S v t₁ t) (fun i => mk (bw t i) 0 0) (d + 2) := by
  have ht₁' : (t₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht₁
  have ht' : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 ht.ne')
  have h1 : ∀ i, Sn S v t₁ t (mk (bw t i) 0 0) = mk 0 ((t₁ : ℂ) • bw t i) 0 := fun i => by
    rw [Sn_mk, map_zero, map_zero, add_zero]
  have h2 : ∀ i l, (Sn S v t₁ t ^ (l + 2)) (mk (bw t i) 0 0) = ((t₁ : ℂ) * (t : ℂ) ^ 2) • en ((S ^ l) (v i)) :=
    fun i l => by
      rw [pow_add_apply, pow_succ_apply, pow_one, h1, Sn_mk, smul_zero, map_smul, Tn_bw v t ht, map_zero, add_zero,
        ← en_apply, Sn_pow_en, smul_smul, map_smul, map_smul]
  refine IsLevel.of_span (by omega) ?_ hn ?_ fun y _ => ?_
  · refine ContinuousLinearMap.ext fun y => ?_
    rw [pow_add_apply, pow_succ_apply, pow_one, Sn_Sn, Sn_pow_en, h.pow]
    exact (en (I := I) (E := E)).map_zero
  · have h3 : Module.finrank ℂ (NW I) = Fintype.card I := by
      rw [finrank_piLp, Module.finrank_self, mul_one]
    rw [(WithLp.linearEquiv 2 ℂ _).finrank_eq, Module.finrank_prod, (WithLp.linearEquiv 2 ℂ _).finrank_eq,
      Module.finrank_prod, h3, h.finrank]
    ring
  · obtain ⟨M, hM⟩ : ∃ M, M = Submodule.span ℂ (Set.range fun q : I × Fin (d + 2) =>
      (Sn S v t₁ t ^ (q.2 : ℕ)) (mk (bw t q.1) 0 0)) := ⟨_, rfl⟩
    have h3 : ∀ i l, l < d + 2 → (Sn S v t₁ t ^ l) (mk (bw t i) 0 0) ∈ M := fun i l hl => by
      rw [hM]
      exact Submodule.subset_span ⟨(i, ⟨l, hl⟩), rfl⟩
    have h4 : ∀ x : E, en x ∈ M := fun x => by
      have h5 := Submodule.mem_map_of_mem (f := (en (I := I) (E := E)).toLinearMap)
        (h.span (Submodule.mem_top (x := x)))
      rw [Submodule.map_span] at h5
      refine Submodule.span_le.2 ?_ h5
      rintro _ ⟨_, ⟨⟨i, l⟩, rfl⟩, rfl⟩
      have h6 := M.smul_mem ((t₁ : ℂ) * (t : ℂ) ^ 2)⁻¹ (h3 i (l + 2) (by omega))
      rwa [h2, inv_smul_smul₀ (mul_ne_zero ht₁' ht')] at h6
    have h5 : ∀ a : NW I, mk a 0 0 ∈ M := fun a => by
      have h6 : (mk a 0 0 : NSp I E) = ∑ i, cf t i a • mk (bw t i) 0 0 := by
        let f : NW I →ₗ[ℂ] NSp I E :=
          { toFun := fun a => mk a 0 0
            map_add' := fun a b => by rw [mk_add, add_zero, add_zero]
            map_smul' := fun c a => by rw [RingHom.id_apply, mk_smul, smul_zero, smul_zero] }
        change f a = ∑ i, cf t i a • f (bw t i)
        rw [← (sum_cf_bw ht a), map_sum]
        simp only [map_smul, sum_cf_bw ht a]
      rw [h6]
      exact M.sum_mem fun i _ => M.smul_mem _ (h3 i 0 (by omega))
    have h6 : ∀ a : NW I, mk 0 a 0 ∈ M := fun a => by
      have h7 : (mk 0 a 0 : NSp I E) = ∑ i, (cf t i a * (t₁ : ℂ)⁻¹) • mk 0 ((t₁ : ℂ) • bw t i) 0 := by
        let f : NW I →ₗ[ℂ] NSp I E :=
          { toFun := fun a => mk 0 a 0
            map_add' := fun a b => by rw [mk_add, add_zero, add_zero]
            map_smul' := fun c a => by rw [RingHom.id_apply, mk_smul, smul_zero, smul_zero] }
        change f a = ∑ i, (cf t i a * (t₁ : ℂ)⁻¹) • f ((t₁ : ℂ) • bw t i)
        simp only [map_smul, mul_smul, inv_smul_smul₀ ht₁']
        nth_rw 1 [← sum_cf_bw ht a]
        rw [map_sum]
        simp only [map_smul]
      rw [h7]
      refine M.sum_mem fun i _ => M.smul_mem _ ?_
      have h8 := h3 i 1 (by omega)
      rwa [pow_one, h1] at h8
    rw [← hM]
    have h7 : y = mk y.fst.fst 0 0 + mk 0 y.fst.snd 0 + en y.snd := by
      rw [en_apply, mk_add, mk_add, add_zero, zero_add, add_zero, add_zero, zero_add, zero_add, mk_eta]
    rw [h7]
    exact M.add_mem (M.add_mem (h5 _) (h6 _)) (h4 _)

theorem pr_Tn (ht : 0 < t) (i : I) (ν : NW I) : h.pr i (Tn v t ν) = Tn v t (cf t i ν • bw t i) := by
  rw [map_smul, Tn_bw v t ht, Tn_apply, map_sum, Finset.sum_eq_single i, map_smul, h.pr_v, ite_eq_left rfl, mul_smul]
  · intro j _ hj
    rw [map_smul, h.pr_v, ite_eq_right hj, smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- **The projections onto the blocks** of the new level. -/
theorem pr_Sn (ht : 0 < t) (h' : IsLevel (Sn S v t₁ t) (fun i => mk (bw t i) 0 0) (d + 2)) (i : I) (y : NSp I E) :
    h'.pr i y = mk (cf t i y.fst.fst • bw t i) (cf t i y.fst.snd • bw t i) (h.pr i y.snd) := by
  let A : NSp I E →L[ℂ] NSp I E := LinearMap.toContinuousLinearMap
    { toFun := fun y => mk (cf t i y.fst.fst • bw t i) (cf t i y.fst.snd • bw t i) (h.pr i y.snd)
      map_add' := fun y z => by
        rw [mk_add]
        change mk (cf t i (y.fst.fst + z.fst.fst) • bw t i) (cf t i (y.fst.snd + z.fst.snd) • bw t i)
          (h.pr i (y.snd + z.snd)) = _
        rw [map_add, map_add, map_add, add_smul, add_smul]
      map_smul' := fun c y => by
        rw [RingHom.id_apply, mk_smul]
        change mk (cf t i (c • y.fst.fst) • bw t i) (cf t i (c • y.fst.snd) • bw t i) (h.pr i (c • y.snd)) = _
        rw [map_smul, map_smul, map_smul, smul_assoc, smul_assoc] }
  have h1 : ∀ y, A (Sn S v t₁ t y) = Sn S v t₁ t (A y) := fun y => by
    change mk (cf t i 0 • bw t i) (cf t i ((t₁ : ℂ) • y.fst.fst) • bw t i) (h.pr i (Tn v t y.fst.snd + S y.snd)) =
      mk 0 ((t₁ : ℂ) • (cf t i y.fst.fst • bw t i)) (Tn v t (cf t i y.fst.snd • bw t i) + S (h.pr i y.snd))
    have h2 : h.pr i (S y.snd) = S (h.pr i y.snd) := (DFunLike.congr_fun (h.pr_comm i) y.snd).symm
    rw [map_zero, zero_smul, map_smul, smul_assoc, map_add, pr_Tn h ht, h2]
  have h2 : ∀ l y, A ((Sn S v t₁ t ^ l) y) = (Sn S v t₁ t ^ l) (A y) := fun l => by
    induction l with
    | zero => exact fun _ => rfl
    | succ l ih =>
      intro y
      rw [pow_succ_apply, h1, ih, pow_succ_apply]
  have h3 : h'.pr i = A := h'.hom_ext fun j l _ => by
    rw [h'.pr_pow, h2]
    have h4 : A (mk (bw t j) 0 0) = if j = i then mk (bw t j) 0 0 else 0 := by
      change mk (cf t i (bw t j) • bw t i) (cf t i 0 • bw t i) (h.pr i 0) = _
      rw [cf_bw ht, map_zero, map_zero, zero_smul]
      split_ifs with hj
      · rw [one_smul, hj]
      · rw [zero_smul]
        rfl
    rw [h4]
    split_ifs
    · rfl
    · exact (map_zero _).symm
  rw [h3]
  rfl

end Space

end FinInv.CompLat
