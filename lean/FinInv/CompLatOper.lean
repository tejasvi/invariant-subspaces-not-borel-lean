import FinInv.CompLatBlock
import FinInv.Base0E

/-!
# Operators on the space `E'`

The notation is that of `FinInv/CompLatGlue.lean`. An operator `T` on `F` acts on all blocks of `E'` (`lft T`).

* `norm_gl_le_mul`, `norm_le_gl_mul`, `norm_lft_le`: the norm of `E'` and the norm of the orthogonal sum `G` are
  equivalent, with constants that depend on the array and on `λ`, but not on `F`.
* `lft_level`: if `T` is cyclic and nilpotent on `F`, then `lft T` is a level with the blocks `F_p`, `p ∈ Ω(P')`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP.Base41 Classical

section Oper

variable {P' : Type} [Lattice P'] [BoundedOrder P'] [Fintype P'] {K D Y F : Type} [Fintype K] [NormedAddCommGroup D]
  [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [FiniteDimensional ℂ Y] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {row col : K → P'} (Φ : (PiLp 2 fun _ : K => D) ≃L[ℂ] Y) {e : Bool → (PiLp 2 fun _ : K => D) →ₗᵢ[ℂ] F}
  {lam : Bool → ℝ} (hlam : ∀ σ, lam σ ≠ 0)

/-! ### The two norms -/

theorem norm_le_of_apply {ι V V' : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedAddCommGroup V']
    {x : PiLp 2 fun _ : ι => V} {y : PiLp 2 fun _ : ι => V'} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖y i‖ ≤ c * ‖x i‖) :
    ‖y‖ ≤ c * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

theorem norm_uu_le (σ : Bool) (f : GB P' F) : ‖uu e σ f‖ ≤ ‖f‖ := by
  have h1 := norm_le_of_apply (x := f) (y := uu e σ f) zero_le_one fun p => by
    rw [one_mul]
    exact norm_iadj_le (e σ) (f p)
  rwa [one_mul] at h1

theorem norm_cc_le_card (u : WB P' K D) : ‖cc col u‖ ≤ Fintype.card (Om P') * ‖u‖ := by
  rw [cc_apply]
  exact sum_norm_le_card fun p => (norm_msk_le _ _).trans (PiLp.norm_apply_le u p)

theorem norm_rst_le (f : GB P' F) : ‖rst e f‖ ≤ 3 * ‖f‖ := by
  refine norm_le_of_apply (by norm_num) fun p => ?_
  rw [rst_apply, Fintype.sum_bool]
  have h1 : ∀ σ, ‖e σ (iadj (e σ) (f p))‖ ≤ ‖f p‖ := fun σ => by
    rw [(e σ).norm_map]
    exact norm_iadj_le _ _
  have h2 := norm_sub_le (f p) (e true (iadj (e true) (f p)) + e false (iadj (e false) (f p)))
  have h3 := norm_add_le (e true (iadj (e true) (f p))) (e false (iadj (e false) (f p)))
  linarith [h1 true, h1 false]

theorem norm_ww_le_card (σ : Bool) (f : GB P' F) :
    ‖ww row col e σ f‖ ≤ (1 + Fintype.card (Om P') * Fintype.card (Om P')) * ‖f‖ := by
  have h0 : (0 : ℝ) ≤ Fintype.card (Om P') := Nat.cast_nonneg _
  have h1 := norm_uu_le (e := e) σ f
  have h2 := norm_cc_le_card (col := col) (uu e σ f)
  have h3 := norm_rr_le (row := row) (cc col (uu e σ f))
  have h4 := norm_sub_le (uu e σ f) (rr row (cc col (uu e σ f)))
  have h5 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 h0)) h0
  change ‖uu e σ f - rr row (cc col (uu e σ f))‖ ≤ _
  nlinarith

/-- The first constant. -/
noncomputable def cst₁ (Φ : (PiLp 2 fun _ : K => D) ≃L[ℂ] Y) (lam : Bool → ℝ) (P' : Type) [Lattice P'] [Fintype P'] :
    ℝ :=
  ∑ σ, (‖(Φ : (PiLp 2 fun _ : K => D) →L[ℂ] Y)‖ * Fintype.card (Om P') +
    |lam σ| * (1 + Fintype.card (Om P') * Fintype.card (Om P'))) + 3

/-- The second constant. -/
noncomputable def cst₂ (Φ : (PiLp 2 fun _ : K => D) ≃L[ℂ] Y) (lam : Bool → ℝ) (P' : Type) [Lattice P'] [Fintype P'] :
    ℝ :=
  ∑ σ, (|lam σ|⁻¹ + Fintype.card (Om P') * ‖(Φ.symm : Y →L[ℂ] PiLp 2 fun _ : K => D)‖) + 1

theorem cst₁_nonneg : 0 ≤ cst₁ Φ lam P' := by
  unfold cst₁
  positivity

theorem cst₂_nonneg : 0 ≤ cst₂ Φ lam P' := by
  unfold cst₂
  positivity

theorem sq_sum_le {a b c d x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2) + x ^ 2 ≤ (a + b + (c + d) + x) ^ 2 := by
  have h1 := mul_nonneg ha hb
  have h2 := mul_nonneg hc hd
  have h3 := mul_nonneg (add_nonneg ha hb) (add_nonneg hc hd)
  have h4 := mul_nonneg (add_nonneg (add_nonneg ha hb) (add_nonneg hc hd)) hx
  nlinarith

theorem norm_gl_le_sum (f : GB P' F) : ‖gl row col Φ e hlam f‖ ≤
    ∑ σ, (‖Φ (cc col (uu e σ f))‖ + |lam σ| * ‖ww row col e σ f‖) + ‖rst e f‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [norm_sq_gl, Fintype.sum_bool, Fintype.sum_bool]
  have h1 : ∀ σ, lam σ ^ 2 * ‖ww row col e σ f‖ ^ 2 = (|lam σ| * ‖ww row col e σ f‖) ^ 2 := fun σ => by
    rw [mul_pow, sq_abs]
  rw [h1, h1]
  exact sq_sum_le (norm_nonneg _) (by positivity) (norm_nonneg _) (by positivity) (norm_nonneg _)

theorem norm_gl_le_mul (f : GB P' F) : ‖gl row col Φ e hlam f‖ ≤ cst₁ Φ lam P' * ‖f‖ := by
  refine (norm_gl_le_sum Φ hlam f).trans ?_
  unfold cst₁
  rw [add_mul, Finset.sum_mul]
  refine add_le_add (Finset.sum_le_sum fun σ _ => ?_) (norm_rst_le f)
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    refine ((Φ : (PiLp 2 fun _ : K => D) →L[ℂ] Y).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_cc_le_card _).trans (mul_le_mul_of_nonneg_left (norm_uu_le σ f) (Nat.cast_nonneg _))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_ww_le_card σ f) (abs_nonneg _)

theorem norm_le_gl_mul (f : GB P' F) : ‖f‖ ≤ cst₂ Φ lam P' * ‖gl row col Φ e hlam f‖ := by
  have h0 : f = ∑ σ, ee e σ (uu e σ f) + rst e f := piLp_ext fun p => by
    change f p = (∑ σ, ee e σ (uu e σ f)) p + (f p - ∑ σ, e σ (iadj (e σ) (f p)))
    rw [piLp_sum_apply]
    exact (add_sub_cancel _ _).symm
  have h1 : ∀ σ (u : WB P' K D), ‖ee e σ u‖ ≤ ‖u‖ := fun σ u => by
    have h2 := norm_le_of_apply (x := u) (y := ee e σ u) zero_le_one fun p => by
      rw [one_mul]
      exact ((e σ).norm_map (u p)).le
    rwa [one_mul] at h2
  have h2 : ‖rst e f‖ ≤ ‖gl row col Φ e hlam f‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_gl]
    have h3 : 0 ≤ ∑ σ, (‖Φ (cc col (uu e σ f))‖ ^ 2 + lam σ ^ 2 * ‖ww row col e σ f‖ ^ 2) :=
      Finset.sum_nonneg fun σ _ => by positivity
    linarith
  have h3 : ∀ σ, ‖uu e σ f‖ ≤ (|lam σ|⁻¹ + Fintype.card (Om P') * ‖(Φ.symm : Y →L[ℂ] PiLp 2 fun _ : K => D)‖) *
      ‖gl row col Φ e hlam f‖ := fun σ => by
    have e1 : uu e σ f = ww row col e σ f + rr row (cc col (uu e σ f)) := (sub_add_cancel _ _).symm
    have e2 : ‖ww row col e σ f‖ ≤ |lam σ|⁻¹ * ‖gl row col Φ e hlam f‖ := by
      rw [← div_eq_inv_mul, le_div_iff₀ (abs_pos.2 (hlam σ)), mul_comm]
      exact norm_ww_le Φ hlam σ f
    have e3 : ‖cc col (uu e σ f)‖ ≤ ‖(Φ.symm : Y →L[ℂ] PiLp 2 fun _ : K => D)‖ * ‖gl row col Φ e hlam f‖ := by
      have h4 := (Φ.symm : Y →L[ℂ] PiLp 2 fun _ : K => D).le_opNorm (Φ (cc col (uu e σ f)))
      change ‖Φ.symm (Φ (cc col (uu e σ f)))‖ ≤ _ at h4
      rw [ContinuousLinearEquiv.symm_apply_apply] at h4
      exact h4.trans (mul_le_mul_of_nonneg_left (norm_cc_le Φ hlam σ f) (norm_nonneg _))
    calc ‖uu e σ f‖ ≤ ‖ww row col e σ f‖ + ‖rr row (cc col (uu e σ f))‖ := by
          conv_lhs => rw [e1]
          exact norm_add_le _ _
      _ ≤ |lam σ|⁻¹ * ‖gl row col Φ e hlam f‖ + Fintype.card (Om P') *
          (‖(Φ.symm : Y →L[ℂ] PiLp 2 fun _ : K => D)‖ * ‖gl row col Φ e hlam f‖) :=
          add_le_add e2 ((norm_rr_le _).trans (mul_le_mul_of_nonneg_left e3 (Nat.cast_nonneg _)))
      _ = _ := by ring
  unfold cst₂
  rw [add_mul, one_mul, Finset.sum_mul]
  calc ‖f‖ = ‖∑ σ, ee e σ (uu e σ f) + rst e f‖ := by rw [← h0]
    _ ≤ ∑ σ, ‖ee e σ (uu e σ f)‖ + ‖rst e f‖ := (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun σ _ => (h1 σ _).trans (h3 σ)) h2

/-! ### Operators on all blocks -/

/-- The operator `T` on every block. -/
noncomputable def dia (T : F →L[ℂ] F) : GB P' F →L[ℂ] GB P' F := LinearMap.toContinuousLinearMap
  { toFun := fun f => WithLp.toLp 2 fun p => T (f p)
    map_add' := fun f g => piLp_ext fun p => map_add T (f p) (g p)
    map_smul' := fun c f => piLp_ext fun p => map_smul T c (f p) }

theorem dia_apply (T : F →L[ℂ] F) (f : GB P' F) (p : Om P') : dia T f p = T (f p) := rfl

variable (row col e) in
/-- The operator `T` on every block, on `E'`. -/
noncomputable def lft₀ (T : F →L[ℂ] F) : GSp row col Φ e lam →L[ℂ] GSp row col Φ e lam :=
  (gl row col Φ e hlam : GB P' F →L[ℂ] GSp row col Φ e lam) ∘L dia T ∘L
    ((gl row col Φ e hlam).symm : GSp row col Φ e lam →L[ℂ] GB P' F)

theorem lft₀_apply (T : F →L[ℂ] F) (x : GSp row col Φ e lam) :
    lft₀ row col Φ e hlam T x = gl row col Φ e hlam (dia T ((gl row col Φ e hlam).symm x)) := rfl

variable (row col e) in
/-- The operator `T` on every block, on `E'`, as a homomorphism of algebras. -/
noncomputable def lft : (F →L[ℂ] F) →ₐ[ℂ] (GSp row col Φ e lam →L[ℂ] GSp row col Φ e lam) where
  toFun := lft₀ row col Φ e hlam
  map_one' := ContinuousLinearMap.ext fun x => (gl row col Φ e hlam).apply_symm_apply x
  map_mul' T T' := ContinuousLinearMap.ext fun x => by
    change _ = lft₀ row col Φ e hlam T (lft₀ row col Φ e hlam T' x)
    rw [lft₀_apply, lft₀_apply, lft₀_apply, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  map_zero' := ContinuousLinearMap.ext fun x => by
    rw [lft₀_apply]
    exact (gl row col Φ e hlam).map_zero
  map_add' T T' := ContinuousLinearMap.ext fun x => (gl row col Φ e hlam).map_add (dia T _) (dia T' _)
  commutes' c := ContinuousLinearMap.ext fun x => by
    change gl row col Φ e hlam (c • (gl row col Φ e hlam).symm x) = c • x
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]

theorem lft_gl (T : F →L[ℂ] F) (f : GB P' F) :
    lft row col Φ e hlam T (gl row col Φ e hlam f) = gl row col Φ e hlam (dia T f) := by
  change gl row col Φ e hlam (dia T ((gl row col Φ e hlam).symm (gl row col Φ e hlam f))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem norm_lft_le (T : F →L[ℂ] F) : ‖lft row col Φ e hlam T‖ ≤ cst₁ Φ lam P' * cst₂ Φ lam P' * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (cst₁_nonneg Φ) (cst₂_nonneg Φ)) (norm_nonneg _))
    fun x => ?_
  obtain ⟨f, rfl⟩ := (gl row col Φ e hlam).surjective x
  rw [lft_gl]
  have h1 : ‖dia T f‖ ≤ ‖T‖ * ‖f‖ := norm_le_of_apply (norm_nonneg _) fun p => T.le_opNorm (f p)
  calc ‖gl row col Φ e hlam (dia T f)‖ ≤ cst₁ Φ lam P' * ‖dia T f‖ := norm_gl_le_mul Φ hlam _
    _ ≤ cst₁ Φ lam P' * (‖T‖ * (cst₂ Φ lam P' * ‖gl row col Φ e hlam f‖)) := mul_le_mul_of_nonneg_left
        (h1.trans (mul_le_mul_of_nonneg_left (norm_le_gl_mul Φ hlam f) (norm_nonneg _))) (cst₁_nonneg Φ)
    _ = _ := by ring

theorem dia_sg (T : F →L[ℂ] F) (p : Om P') (x : F) : dia T (sg p x) = sg p (T x) := by
  refine piLp_ext fun q => ?_
  rw [dia_apply]
  by_cases hq : q = p
  · rw [hq, sg_self, sg_self]
  · rw [sg_ne hq, sg_ne hq, map_zero]

theorem lft_sg (T : F →L[ℂ] F) (p : Om P') (x : F) :
    lft row col Φ e hlam T (gl row col Φ e hlam (sg p x)) = gl row col Φ e hlam (sg p (T x)) := by
  rw [lft_gl, dia_sg]

theorem lft_pow_sg (T : F →L[ℂ] F) (l : ℕ) (p : Om P') (x : F) :
    (lft row col Φ e hlam T ^ l) (gl row col Φ e hlam (sg p x)) = gl row col Φ e hlam (sg p ((T ^ l) x)) := by
  rw [← map_pow, lft_sg]

theorem sum_sg (f : GB P' F) : ∑ p, sg p (f p) = f := by
  refine piLp_ext fun q => ?_
  rw [piLp_sum_apply, Finset.sum_eq_single q]
  · exact sg_self _ _
  · exact fun p _ hp => sg_ne hp.symm _
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The component at `p`, as a linear map. -/
noncomputable def sgL (p : Om P') : F →ₗ[ℂ] GB P' F where
  toFun := sg p
  map_add' x y := piLp_ext fun q => by
    change (Pi.single p (x + y) : Om P' → F) q = (Pi.single p x : Om P' → F) q + (Pi.single p y : Om P' → F) q
    rw [Pi.single_add]
    rfl
  map_smul' c x := piLp_ext fun q => by
    change (Pi.single p (c • x) : Om P' → F) q = c • (Pi.single p x : Om P' → F) q
    rw [Pi.single_smul]
    rfl

/-- **The level on `E'`.** -/
theorem lft_level {W : F →L[ℂ] F} {w : Unit → F} {m : ℕ} (hW : IsLevel W w m)
    (hn : ‖lft row col Φ e hlam W‖ < 1) :
    IsLevel (lft row col Φ e hlam W) (fun p => gl row col Φ e hlam (sg p (w ()))) m := by
  refine IsLevel.of_span hW.pos ?_ hn ?_ fun x _ => ?_
  · rw [← map_pow, hW.pow, map_zero]
  · have h1 : Module.finrank ℂ (GSp row col Φ e lam) = Module.finrank ℂ (GB P' F) :=
      (gl row col Φ e hlam).toLinearEquiv.finrank_eq.symm
    rw [h1, finrank_piLp, hW.finrank, Fintype.card_unit, one_mul]
  · obtain ⟨f, rfl⟩ := (gl row col Φ e hlam).surjective x
    rw [← sum_sg f, map_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    let φ : F →ₗ[ℂ] GSp row col Φ e lam := (gl row col Φ e hlam).toLinearEquiv.toLinearMap ∘ₗ sgL p
    have h1 : ∀ y : F, φ y ∈ Submodule.span ℂ (Set.range fun q : Om P' × Fin m =>
        (lft row col Φ e hlam W ^ (q.2 : ℕ)) (gl row col Φ e hlam (sg q.1 (w ())))) := fun y => by
      have h2 := hW.span (Submodule.mem_top (x := y))
      have h3 := Submodule.mem_map_of_mem (f := φ) h2
      rw [Submodule.map_span] at h3
      refine Submodule.span_mono ?_ h3
      rintro _ ⟨_, ⟨⟨u, l⟩, rfl⟩, rfl⟩
      exact ⟨(p, l), lft_pow_sg Φ hlam W l p (w ())⟩
    exact h1 (f p)

theorem pr_aeval {I V : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {S : V →L[ℂ] V} {v : I → V} {d : ℕ} (h : IsLevel S v d) (i : I) (q : ℂ[X]) (x : V) :
    h.pr i (aeval S q x) = aeval S q (h.pr i x) := by
  rw [aeval_eq_sum_range, sum_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 := DFunLike.congr_fun ((h.pr_comm i).pow_left n).eq x
  change (S ^ n) (h.pr i x) = h.pr i ((S ^ n) x) at h1
  rw [smul_apply, smul_apply, map_smul, h1]

theorem lft_level_pr {W : F →L[ℂ] F} {w : Unit → F} {m : ℕ} (hW : IsLevel W w m)
    (hn : ‖lft row col Φ e hlam W‖ < 1) (p : Om P') (f : GB P' F) :
    (lft_level Φ hlam hW hn).pr p (gl row col Φ e hlam f) = gl row col Φ e hlam (sg p (f p)) := by
  have h1 : ∀ (q : Om P') (y : F), (lft_level Φ hlam hW hn).pr p (gl row col Φ e hlam (sg q y)) =
      if q = p then gl row col Φ e hlam (sg q y) else 0 := fun q y => by
    obtain ⟨r, hr⟩ := hW.exists_aeval () y
    have h2 : hW.pr () y = y := by
      have h3 := hW.sum_pr_apply y
      rwa [Fintype.univ_unit, Finset.sum_singleton] at h3
    rw [h2] at hr
    have h3 : gl row col Φ e hlam (sg q y) = aeval (lft row col Φ e hlam W) r (gl row col Φ e hlam (sg q (w ()))) := by
      rw [aeval_algHom_apply, lft_sg, hr]
    rw [h3, pr_aeval, (lft_level Φ hlam hW hn).pr_v]
    split_ifs
    · rfl
    · exact map_zero _
  conv_lhs => rw [← sum_sg f, map_sum, map_sum]
  rw [Finset.sum_eq_single p]
  · rw [h1, ite_eq_left rfl]
  · exact fun q _ hq => (h1 q _).trans (ite_eq_right hq)
  · exact fun h => absurd (Finset.mem_univ _) h

end Oper

end FinInv.CompLat
