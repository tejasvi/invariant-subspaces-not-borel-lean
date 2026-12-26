import FinInv.CompLatOper

/-!
# Diagonal operators and copies in `E'`

The notation is that of `FinInv/CompLatGlue.lean` and `FinInv/CompLatOper.lean`.

* `lft_dgo`: a diagonal operator on `F` whose vectors are orthogonal to the ranges of the `e σ` is lifted to a
  diagonal operator on `E'`.
* `norm_lft_sub_le`: let `T = ∑_σ e σ A_σ (e σ)* + Z`, where `A_σ` commutes with the projections onto sets of copies
  and `Z` acts on the orthogonal complement of the ranges. If `Φ A_σ Φ⁻¹` is close to `B_σ`, and `A_σ` and `Z` are
  small, then `lft T` is close to `∑_σ jj σ B_σ (jj σ)*`.
* `VV`: the isometry of `E^K`, `K = {1, 2} × A`, into `E'`, for the space `Y = YSp A E K₀ D` of an array.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP.Base41 Classical

section Copies

variable {P' : Type} [Lattice P'] [BoundedOrder P'] [Fintype P'] {K D Y F : Type} [Fintype K] [NormedAddCommGroup D]
  [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [FiniteDimensional ℂ Y] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {row col : K → P'} (Φ : (PiLp 2 fun _ : K => D) ≃L[ℂ] Y) {e : Bool → (PiLp 2 fun _ : K => D) →ₗᵢ[ℂ] F}
  {lam : Bool → ℝ} (hlam : ∀ σ, lam σ ≠ 0)

/-! ### Diagonal operators -/

theorem uu_sg_eq_zero {x : F} (hx : ∀ σ, iadj (e σ) x = 0) (σ : Bool) (p : Om P') : uu e σ (sg p x) = 0 := by
  refine piLp_ext fun q => ?_
  rw [uu_apply]
  by_cases hq : q = p
  · rw [hq, sg_self, hx]
    rfl
  · rw [sg_ne hq, map_zero]
    rfl

/-- The inner product with a vector of a block that is orthogonal to the ranges of the `e σ`. -/
theorem inner_gl_sg {x : F} (hx : ∀ σ, iadj (e σ) x = 0) (p : Om P') (f : GB P' F) :
    inner ℂ (gl row col Φ e hlam (sg p x)) (gl row col Φ e hlam f) = inner ℂ x (f p) := by
  have h1 : ∀ σ, ww row col e σ (sg p x) = 0 := fun σ => by
    unfold ww
    rw [uu_sg_eq_zero hx, map_zero, map_zero, sub_zero]
  have h2 : rst e (sg p x) = sg p x := piLp_ext fun q => by
    rw [rst_apply]
    have h3 : ∀ σ, iadj (e σ) (sg p x q) = 0 := fun σ => congrArg (fun u : WB P' K D => u q) (uu_sg_eq_zero hx σ p)
    simp only [h3, map_zero, Finset.sum_const_zero, sub_zero]
  rw [inner_gl, h2, PiLp.inner_apply]
  have h3 : ∀ σ, inner ℂ (Φ (cc col (uu e σ (sg p x)))) (Φ (cc col (uu e σ f))) +
      (lam σ : ℂ) * (lam σ * inner ℂ (ww row col e σ (sg p x)) (ww row col e σ f)) = 0 := fun σ => by
    rw [h1, uu_sg_eq_zero hx, map_zero, map_zero, inner_zero_left, inner_zero_left, mul_zero, mul_zero, add_zero]
  rw [Finset.sum_eq_zero fun σ _ => h3 σ, zero_add, Finset.sum_eq_single p]
  · rw [sg_self, rst_apply, inner_sub_right, inner_sum, Finset.sum_eq_zero, sub_zero]
    intro σ _
    rw [← inner_conj_symm, ← inner_iadj, hx, inner_zero_right, map_zero]
  · intro q _ hq
    rw [sg_ne hq, inner_zero_left]
  · exact fun h => absurd (Finset.mem_univ _) h

variable {κ : Type} [Fintype κ] {r : κ → F}

variable (row col e) in
/-- The vectors `r k` in the blocks. -/
noncomputable def rb (r : κ → F) (q : Om P' × κ) : GSp row col Φ e lam := gl row col Φ e hlam (sg q.1 (r q.2))

theorem orthonormal_rb (hr : Orthonormal ℂ r) (hre : ∀ σ k, iadj (e σ) (r k) = 0) :
    Orthonormal ℂ (rb row col Φ e hlam r) := by
  rw [orthonormal_iff_ite] at hr ⊢
  rintro ⟨p, k⟩ ⟨q, l⟩
  unfold rb
  rw [inner_gl_sg Φ hlam fun σ => hre σ k]
  by_cases hpq : p = q
  · rw [hpq]
    dsimp only
    rw [sg_self, hr k l]
    simp only [Prod.mk.injEq, true_and]
  · dsimp only
    rw [sg_ne hpq, inner_zero_right, ite_eq_right fun h => hpq (Prod.ext_iff.1 h).1]

theorem lft_dgo (hre : ∀ σ k, iadj (e σ) (r k) = 0) (ν : κ → ℂ) :
    lft row col Φ e hlam (dgo r ν) = dgo (rb row col Φ e hlam r) fun q => ν q.2 := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨f, rfl⟩ := (gl row col Φ e hlam).surjective x
  rw [lft_gl, dgo_apply, Fintype.sum_prod_type]
  have h1 : dia (dgo r ν) f = ∑ p, ∑ k, (ν k * inner ℂ (r k) (f p)) • (sg p (r k) : GB P' F) := by
    rw [← sum_sg (dia (dgo r ν) f)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dia_apply, dgo_apply]
    exact (map_sum (sgL p) _ _).trans (Finset.sum_congr rfl fun k _ => map_smul (sgL p) _ _)
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  unfold rb
  rw [inner_gl_sg Φ hlam fun σ => hre σ k]

/-! ### Operators that are almost block diagonal -/

variable (horth : ∀ x y, inner ℂ (e false x) (e true y) = 0) (hrc : ∀ k, ¬ row k ≤ col k)
include horth

theorem norm_lft_sub_le {A : Bool → (PiLp 2 fun _ : K => D) →L[ℂ] PiLp 2 fun _ : K => D} {B : Bool → Y →L[ℂ] Y}
    {Z : F →L[ℂ] F} {c : ℝ} (hc : 0 ≤ c) (hA : ∀ σ (P : K → Prop) x, A σ (msk P x) = msk P (A σ x))
    (hZ1 : ∀ σ x, Z (e σ x) = 0) (hZ2 : ∀ σ x, iadj (e σ) (Z x) = 0) (h1 : ∀ σ, ‖A σ‖ ≤ c) (h2 : ‖Z‖ ≤ c)
    (h3 : ∀ σ x, ‖Φ (A σ x) - B σ (Φ x)‖ ≤ c * ‖Φ x‖) :
    ‖lft row col Φ e hlam (∑ σ, cj (e σ) (A σ) + Z) - ∑ σ, cj (jj Φ hlam horth hrc σ) (B σ)‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  obtain ⟨f, rfl⟩ := (gl row col Φ e hlam).surjective x
  set T := ∑ σ, cj (e σ) (A σ) + Z with hT
  let y : Bool → PiLp 2 fun _ : K => D := fun σ => Φ.symm (B σ (Φ (cc col (uu e σ f))))
  let g : GB P' F := dia T f - ∑ σ, ee e σ (rr row (y σ))
  have e0 : (lft row col Φ e hlam T - ∑ σ, cj (jj Φ hlam horth hrc σ) (B σ)) (gl row col Φ e hlam f) =
      gl row col Φ e hlam g := by
    rw [_root_.sub_apply, lft_gl, sum_apply, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [cj_apply, iadj_jj, jj_apply]
  rw [e0]
  have hTe : ∀ x : F, T x = ∑ σ, e σ (A σ (iadj (e σ) x)) + Z x := fun x => by
    rw [hT, _root_.add_apply, sum_apply]
    rfl
  have e1 : ∀ σ p, uu e σ (dia T f) p = A σ (uu e σ f p) := fun σ p => by
    rw [uu_apply, dia_apply, hTe, map_add, hZ2, add_zero, map_sum, Finset.sum_eq_single σ]
    · rw [iadj_e horth, ite_eq_left rfl, uu_apply]
    · intro σ' _ h
      rw [iadj_e horth, ite_eq_right h.symm]
    · exact fun h => absurd (Finset.mem_univ _) h
  have e2 : ∀ σ, uu e σ g = uu e σ (dia T f) - rr row (y σ) := fun σ => by
    rw [map_sub, map_sum, Finset.sum_eq_single σ]
    · rw [uu_ee horth, ite_eq_left rfl]
    · intro σ' _ h
      rw [uu_ee horth, ite_eq_right h.symm]
    · exact fun h => absurd (Finset.mem_univ _) h
  have e3 : ∀ σ, cc col (uu e σ (dia T f)) = A σ (cc col (uu e σ f)) := fun σ => by
    rw [cc_apply, cc_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [e1, hA]
  have e4 : ∀ σ, cc col (uu e σ g) = A σ (cc col (uu e σ f)) - y σ := fun σ => by
    rw [e2, map_sub, e3, cc_rr hrc]
  refine norm_gl_le Φ hlam hc (fun σ => ?_) (fun σ => ?_) ?_
  · rw [e4, map_sub]
    change ‖Φ (A σ (cc col (uu e σ f))) - Φ (Φ.symm (B σ (Φ (cc col (uu e σ f)))))‖ ≤ _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact h3 σ _
  · have e5 : ∀ p, ww row col e σ g p = A σ (ww row col e σ f p) := fun p => by
      change uu e σ g p - rr row (cc col (uu e σ g)) p = A σ (uu e σ f p - rr row (cc col (uu e σ f)) p)
      have a1 : uu e σ g p = A σ (uu e σ f p) - rr row (y σ) p := by
        rw [e2, ← e1]
        rfl
      have a2 : rr row (cc col (uu e σ g)) p = A σ (rr row (cc col (uu e σ f)) p) - rr row (y σ) p := by
        rw [e4, map_sub, rr_apply (cc col (uu e σ f)) p, hA]
        rfl
      rw [a1, a2, map_sub]
      abel
    refine norm_le_of_apply hc fun p => ?_
    rw [e5]
    exact ((A σ).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h1 σ) (norm_nonneg _))
  · have e5 : rst e g = rst e (dia T f) := by
      rw [map_sub, map_sum, Finset.sum_eq_zero fun σ _ => rst_ee horth σ _, sub_zero]
    have e6 : ∀ p, rst e g p = Z (rst e f p) := fun p => by
      rw [e5, rst_apply, rst_apply, map_sub, map_sum, Finset.sum_eq_zero fun σ _ => hZ1 σ _, sub_zero, dia_apply]
      have e7 : ∀ σ, iadj (e σ) (T (f p)) = A σ (iadj (e σ) (f p)) := fun σ => e1 σ p
      simp only [e7]
      rw [hTe, add_sub_cancel_left]
    refine norm_le_of_apply hc fun p => ?_
    rw [e6]
    exact (Z.le_opNorm _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

end Copies

/-! ### The copies of `E` -/

section Isometry

variable {P' A : Type} [Lattice P'] [BoundedOrder P'] [Fintype P'] [Fintype A] {K K₀ D E F : Type} [Fintype K]
  [Fintype K₀] [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] {row col : K → P'} (Φ : (PiLp 2 fun _ : K => D) ≃L[ℂ] YSp A E K₀ D)
  {e : Bool → (PiLp 2 fun _ : K => D) →ₗᵢ[ℂ] F} {lam : Bool → ℝ} (hlam : ∀ σ, lam σ ≠ 0)
  (horth : ∀ x y, inner ℂ (e false x) (e true y) = 0) (hrc : ∀ k, ¬ row k ≤ col k)

/-- The vector of `Y` with the components of `x` with the index `σ` in `E^A`. -/
noncomputable def yOf (σ : Bool) : (PiLp 2 fun _ : Bool × A => E) →ₗ[ℂ] YSp A E K₀ D where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 fun α => x (σ, α), 0)
  map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext rfl (add_zero (0 : PiLp 2 fun _ : K₀ => D)).symm)
  map_smul' c _ := WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero (A := PiLp 2 fun _ : K₀ => D) c).symm)

theorem inner_yOf (σ : Bool) (x : PiLp 2 fun _ : Bool × A => E) (y : YSp A E K₀ D) :
    inner ℂ (yOf (K₀ := K₀) (D := D) σ x) y = ∑ α, inner ℂ (x (σ, α)) (y.fst α) := by
  refine (WithLp.prod_inner_apply _ _).trans ?_
  have h1 : inner ℂ (0 : PiLp 2 fun _ : K₀ => D) y.snd = 0 := inner_zero_left _
  exact (congrArg₂ (· + ·) (PiLp.inner_apply _ _) h1).trans (add_zero _)

/-- The map of `E^K` into `E'`. -/
noncomputable def vvL : (PiLp 2 fun _ : Bool × A => E) →ₗ[ℂ] GSp row col Φ e lam :=
  ∑ σ, (jj Φ hlam horth hrc σ).toLinearMap ∘ₗ yOf σ

theorem vvL_apply (x : PiLp 2 fun _ : Bool × A => E) :
    vvL Φ hlam horth hrc x = ∑ σ, jj Φ hlam horth hrc σ (yOf σ x) := by
  unfold vvL
  rw [LinearMap.sum_apply]
  rfl

theorem inner_vvL (x : PiLp 2 fun _ : Bool × A => E) (f : GB P' F) :
    inner ℂ (vvL Φ hlam horth hrc x) (gl row col Φ e hlam f) =
      ∑ i : Bool × A, inner ℂ (x i) ((Φ (cc col (uu e i.1 f))).fst i.2) := by
  rw [vvL_apply, sum_inner, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun σ _ => (inner_jj Φ hlam horth hrc σ _ f).trans (inner_yOf σ x _)

theorem inner_jj_jj (σ σ' : Bool) (y y' : YSp A E K₀ D) :
    inner ℂ (jj Φ hlam horth hrc σ y) (jj Φ hlam horth hrc σ' y') = if σ = σ' then inner ℂ y y' else 0 := by
  rw [jj_apply Φ hlam horth hrc σ', inner_jj, uu_ee horth]
  split_ifs
  · rw [cc_rr hrc, ContinuousLinearEquiv.apply_symm_apply]
  · rw [map_zero, map_zero, inner_zero_right]

/-- **The isometry of `E^K` into `E'`.** -/
noncomputable def VV : (PiLp 2 fun _ : Bool × A => E) →ₗᵢ[ℂ] GSp row col Φ e lam where
  toLinearMap := vvL Φ hlam horth hrc
  norm_map' x := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 : inner ℂ (vvL Φ hlam horth hrc x) (vvL Φ hlam horth hrc x) = inner ℂ x x := by
      rw [vvL_apply, sum_inner, PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [inner_sum, Finset.sum_eq_single σ]
      · rw [inner_jj_jj, ite_eq_left rfl, inner_yOf]
        rfl
      · intro σ' _ h
        rw [inner_jj_jj, ite_eq_right h.symm]
      · exact fun h => absurd (Finset.mem_univ _) h
    have h2 := congrArg (RCLike.re : ℂ → ℝ) h1
    rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2

theorem VV_apply (x : PiLp 2 fun _ : Bool × A => E) :
    VV Φ hlam horth hrc x = ∑ σ, jj Φ hlam horth hrc σ (yOf σ x) := vvL_apply Φ hlam horth hrc x

theorem iadj_VV (f : GB P' F) (i : Bool × A) :
    iadj (VV Φ hlam horth hrc) (gl row col Φ e hlam f) i = (Φ (cc col (uu e i.1 f))).fst i.2 := by
  have h1 : iadj (VV Φ hlam horth hrc) (gl row col Φ e hlam f) =
      WithLp.toLp 2 fun i : Bool × A => (Φ (cc col (uu e i.1 f))).fst i.2 := ext_inner_left ℂ fun x => by
    rw [inner_iadj, PiLp.inner_apply]
    exact inner_vvL Φ hlam horth hrc x f
  rw [h1]

/-- The operator with the entries `G i` on the diagonal. -/
noncomputable def bd {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (G : ι → V →L[ℂ] V) : (PiLp 2 fun _ : ι => V) →L[ℂ] PiLp 2 fun _ : ι => V := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 fun i => G i (x i)
    map_add' := fun x y => piLp_ext fun i => map_add (G i) (x i) (y i)
    map_smul' := fun c x => piLp_ext fun i => map_smul (G i) c (x i) }

theorem bd_apply {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (G : ι → V →L[ℂ] V) (x : PiLp 2 fun _ : ι => V) (i : ι) : bd G x i = G i (x i) := rfl

/-- The operator on `Y` that acts on the copies in `E^A` and is `0` on the other copies. -/
noncomputable def yG (G : A → E →L[ℂ] E) : YSp A E K₀ D →L[ℂ] YSp A E K₀ D := LinearMap.toContinuousLinearMap
  { toFun := fun y => WithLp.toLp 2 (WithLp.toLp 2 fun α => G α (y.fst α), 0)
    map_add' := fun y y' => WithLp.ofLp_injective 2 (Prod.ext
      (WithLp.ofLp_injective 2 (funext fun α => map_add (G α) (y.fst α) (y'.fst α)))
      (add_zero (0 : PiLp 2 fun _ : K₀ => D)).symm)
    map_smul' := fun c y => WithLp.ofLp_injective 2 (Prod.ext
      (WithLp.ofLp_injective 2 (funext fun α => map_smul (G α) c (y.fst α)))
      (smul_zero (A := PiLp 2 fun _ : K₀ => D) c).symm) }

theorem cj_VV (G : Bool × A → E →L[ℂ] E) :
    cj (VV Φ hlam horth hrc) (bd G) = ∑ σ, cj (jj Φ hlam horth hrc σ) (yG fun α => G (σ, α)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  obtain ⟨f, rfl⟩ := (gl row col Φ e hlam).surjective x
  rw [cj_apply, VV_apply, sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [cj_apply, iadj_jj]
  congr 1
  refine WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (funext fun α => ?_)) rfl)
  change G (σ, α) (iadj (VV Φ hlam horth hrc) (gl row col Φ e hlam f) (σ, α)) = G (σ, α) _
  rw [iadj_VV]

end Isometry

end FinInv.CompLat
