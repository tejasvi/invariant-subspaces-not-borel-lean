import FinInv.CompLatLiftEst
import FinInv.CompLatNext

/-!
# The lift of an array

The notation is that of `FinInv/CompLatArray.lean` and `FinInv/CompLatLift.lean`. This is Lemma 3.2 of T. S. Tomar,
"Compact lattices of invariant subspaces", version 3, for the arrays `Arr`. For the credits see
`FinInv/CompLatLift.lean`.

* `ac g`: the action of a family of polynomials, indexed by the types, on the space `Y` of an array. `Typed j`: the
  linear map `j : D^M → Y` respects this action.
* `yInc`: the inclusion of `Y` into the orthogonal sum of `Y` and further copies of `D`.
* `Sub 𝔞 𝔟 U`: the array `𝔟` contains `𝔞`: the isometry `U` is compatible with sets of rows and of columns, respects the
  types, and is the identity on `E^A`. `Sub.trans`.
* `MapsLU 𝔞 B p q`: the operator `B` maps the lower space of `p` into the upper space of `q`. `Sub.mapsLU`: this
  passes to the compression `U* B U`.
* `liftArr`: the enlarged array. `sub_liftArr`: it contains the given array.
* `exists_lift_arr`: **Lemma 3.2**, for a family `𝔉` of sets of pairs. Let the rows of `𝔞` belong to `I₀`, the columns
  to `J₀`, and suppose that for all `S ∈ 𝔉`, `i ∈ I₀` and `c ∈ J₀` there is `(a, b) ∈ S` with `i ≰ b` and `a ≰ c`. Then
  there is an array `𝔟 ⊇ 𝔞` such that for every `S ∈ 𝔉` and every operator `B` with `‖B‖ ≤ 1` that maps the lower space
  of `a` into the upper space of `b` for all `(a, b) ∈ S` the compression of `B` almost maps the range of `j` into
  itself. Precisely, for every `δ > 0` the array can be chosen such that for every `x ∈ D^M` there is `x'` with
  `‖U* B U j x - j x'‖ ≤ δ ‖x‖`, where `‖x‖` is the maximum of the norms of the components. In place of part (b) of the
  lemma: if the pairs can be chosen with `a ∈ I₁` and `b ∈ J₁`, where `I₀ ⊆ I₁` and `J₀ ⊆ J₁`, then the rows of `𝔟`
  belong to `I₁` and the columns to `J₁`. The index `î` of the paper is a pair of a row and an element of `𝔉`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 ISP.Base41 Classical

section Arrays

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup D]
  [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ} (h : IsLevel S v d)
  (z : D →L[ℂ] D)

/-! ### The action of families of polynomials, and the inclusion -/

/-- The action of a family of polynomials on `Y`. -/
noncomputable def ac {K₀ : Type} [Fintype K₀] (ty₀ : K₀ → A × Om P) (g : A × Om P → ℂ[X]) :
    YSp A E K₀ D →ₗ[ℂ] YSp A E K₀ D where
  toFun y := WithLp.toLp 2 (WithLp.toLp 2 fun α => ∑ p, aeval S (g (α, p)) (h.pr p (y.fst α)),
    WithLp.toLp 2 fun k => aeval z (g (ty₀ k)) (y.snd k))
  map_add' x y := by
    refine congrArg (WithLp.toLp 2) (Prod.ext (piLp_ext fun α => ?_) (piLp_ext fun k => ?_))
    · change ∑ p, aeval S (g (α, p)) (h.pr p (x.fst α + y.fst α)) = ∑ p, aeval S (g (α, p)) (h.pr p (x.fst α)) +
        ∑ p, aeval S (g (α, p)) (h.pr p (y.fst α))
      simp only [map_add, Finset.sum_add_distrib]
    · exact map_add _ _ _
  map_smul' c x := by
    refine congrArg (WithLp.toLp 2) (Prod.ext (piLp_ext fun α => ?_) (piLp_ext fun k => ?_))
    · change ∑ p, aeval S (g (α, p)) (h.pr p (c • x.fst α)) = c • ∑ p, aeval S (g (α, p)) (h.pr p (x.fst α))
      simp only [map_smul, Finset.smul_sum]
    · exact map_smul _ _ _

variable {h z}

/-- The map `j` respects the types. -/
def Typed {K₀ M : Type} [Fintype K₀] (h : IsLevel S v d) (z : D →L[ℂ] D) (ty₀ : K₀ → A × Om P) (tyM : M → A × Om P)
    (j : (M → D) →ₗ[ℂ] YSp A E K₀ D) : Prop :=
  ∀ (g : A × Om P → ℂ[X]) (x : M → D), j (fun m => aeval z (g (tyM m)) (x m)) = ac h z ty₀ g (j x)

/-- The inclusion of `Y` into the sum with further copies of `D`. -/
noncomputable def yInc (A E K₀ D R : Type) [Fintype A] [Fintype K₀] [Fintype R] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup D] [InnerProductSpace ℂ D] :
    YSp A E K₀ D →ₗᵢ[ℂ] YSp A E (K₀ ⊕ R) D where
  toFun y := WithLp.toLp 2 (y.fst, WithLp.toLp 2 (Sum.elim (fun k => y.snd k) fun _ => 0))
  map_add' x y := by
    refine congrArg (WithLp.toLp 2) (Prod.ext rfl (piLp_ext fun k => ?_))
    rcases k with k | k
    · rfl
    · exact (add_zero (0 : D)).symm
  map_smul' c x := by
    refine congrArg (WithLp.toLp 2) (Prod.ext rfl (piLp_ext fun k => ?_))
    rcases k with k | k
    · rfl
    · exact (smul_zero c).symm
  norm_map' y := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2 y]
    refine (WithLp.prod_norm_sq_eq_of_L2 _).trans (congrArg (‖y.fst‖ ^ 2 + ·) ?_)
    refine (PiLp.norm_sq_eq_of_L2 _ _).trans ?_
    rw [Fintype.sum_sum_type, PiLp.norm_sq_eq_of_L2]
    refine (congrArg (_ + ·) (Finset.sum_eq_zero fun k _ => ?_)).trans (add_zero _)
    change ‖(0 : D)‖ ^ 2 = 0
    rw [norm_zero, zero_pow two_ne_zero]

theorem yInc_apply {K₀ R : Type} [Fintype K₀] [Fintype R] (y : YSp A E K₀ D) : yInc A E K₀ D R y =
    WithLp.toLp 2 (y.fst, WithLp.toLp 2 (Sum.elim (fun k => y.snd k) fun _ => 0)) := rfl

theorem iadj_yInc {K₀ R : Type} [Fintype K₀] [Fintype R] (w : YSp A E (K₀ ⊕ R) D) :
    iadj (yInc A E K₀ D R) w = WithLp.toLp 2 (w.fst, WithLp.toLp 2 fun k => w.snd (.inl k)) :=
  ext_inner_left ℂ fun x => by
    rw [inner_iadj]
    have h1 : inner ℂ (yInc A E K₀ D R x) w = inner ℂ x.fst w.fst +
        inner ℂ (WithLp.toLp 2 (Sum.elim (fun k => x.snd k) fun _ => 0) : PiLp 2 fun _ : K₀ ⊕ R => D) w.snd := rfl
    have h2 : inner ℂ x (WithLp.toLp 2 (w.fst, WithLp.toLp 2 fun k => w.snd (.inl k)) : YSp A E K₀ D) =
        inner ℂ x.fst w.fst + inner ℂ x.snd (WithLp.toLp 2 fun k => w.snd (.inl k) : PiLp 2 fun _ : K₀ => D) := rfl
    rw [h1, h2, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
    refine congrArg (_ + ·) ((congrArg (_ + ·) (Finset.sum_eq_zero fun k _ => ?_)).trans (add_zero _))
    exact inner_zero_left _

/-! ### Subarrays -/

variable {φ : A → P' →o P} {s : Bool} {ϱ : ℝ}

/-- `Φ` respects the types. -/
theorem Arr.act (𝔞 : Arr h z φ s ϱ) (g : A × Om P → ℂ[X]) (x : PiLp 2 fun _ : 𝔞.K => D) :
    𝔞.Φ (WithLp.toLp 2 fun k => aeval z (g (𝔞.ty k)) (x k)) = ac h z 𝔞.ty₀ g (𝔞.Φ x) :=
  WithLp.ofLp_injective 2 (Prod.ext (piLp_ext fun α => 𝔞.act_fst g x α) (piLp_ext fun k => 𝔞.act_snd g x k))

/-- The array `𝔟` contains the array `𝔞`. -/
structure Sub (𝔞 𝔟 : Arr h z φ s ϱ) (U : YSp A E 𝔞.K₀ D →ₗᵢ[ℂ] YSp A E 𝔟.K₀ D) : Prop where
  lower : ∀ (Q : P' → Prop) (x : PiLp 2 fun _ : 𝔞.K => D), (∀ k, ¬ Q (𝔞.row k) → x k = 0) →
    ∃ x' : PiLp 2 fun _ : 𝔟.K => D, (∀ k, ¬ Q (𝔟.row k) → x' k = 0) ∧ 𝔟.Φ x' = U (𝔞.Φ x)
  upper : ∀ (Q : P' → Prop) (x : PiLp 2 fun _ : 𝔟.K => D), (∀ k, ¬ Q (𝔟.col k) → x k = 0) →
    ∃ x' : PiLp 2 fun _ : 𝔞.K => D, (∀ k, ¬ Q (𝔞.col k) → x' k = 0) ∧ iadj U (𝔟.Φ x) = 𝔞.Φ x'
  act : ∀ g y, U (ac h z 𝔞.ty₀ g y) = ac h z 𝔟.ty₀ g (U y)
  base : ∀ y : PiLp 2 fun _ : A => E, U (WithLp.toLp 2 (y, 0)) = WithLp.toLp 2 (y, 0)

theorem Sub.trans {𝔞 𝔟 𝔠 : Arr h z φ s ϱ} {U : YSp A E 𝔞.K₀ D →ₗᵢ[ℂ] YSp A E 𝔟.K₀ D}
    {U' : YSp A E 𝔟.K₀ D →ₗᵢ[ℂ] YSp A E 𝔠.K₀ D} (h1 : Sub 𝔞 𝔟 U) (h2 : Sub 𝔟 𝔠 U') : Sub 𝔞 𝔠 (U'.comp U) where
  lower Q x hx := by
    obtain ⟨x', a1, a2⟩ := h1.lower Q x hx
    obtain ⟨x'', b1, b2⟩ := h2.lower Q x' a1
    exact ⟨x'', b1, b2.trans (congrArg U' a2)⟩
  upper Q x hx := by
    obtain ⟨x', a1, a2⟩ := h2.upper Q x hx
    obtain ⟨x'', b1, b2⟩ := h1.upper Q x' a1
    refine ⟨x'', b1, ?_⟩
    rw [iadj_comp, a2, b2]
  act g y := (congrArg U' (h1.act g y)).trans (h2.act g (U y))
  base y := (congrArg U' (h1.base y)).trans (h2.base y)

/-- A typed map into `Y` is a typed map into the larger space. -/
theorem Sub.typed {𝔞 𝔟 : Arr h z φ s ϱ} {U : YSp A E 𝔞.K₀ D →ₗᵢ[ℂ] YSp A E 𝔟.K₀ D} (h1 : Sub 𝔞 𝔟 U) {M : Type}
    {tyM : M → A × Om P} {j : (M → D) →ₗ[ℂ] YSp A E 𝔞.K₀ D} (hj : Typed h z 𝔞.ty₀ tyM j) :
    Typed h z 𝔟.ty₀ tyM (U.toLinearMap ∘ₗ j) := fun g x => (congrArg U (hj g x)).trans (h1.act g (j x))

/-- The operator `B` maps the lower space of `p` into the upper space of `q`. -/
def MapsLU (𝔞 : Arr h z φ s ϱ) (B : YSp A E 𝔞.K₀ D →L[ℂ] YSp A E 𝔞.K₀ D) (p q : P') : Prop :=
  ∀ x : PiLp 2 fun _ : 𝔞.K => D, (∀ k, ¬ 𝔞.row k ≤ p → x k = 0) → ∀ k, q ≤ 𝔞.col k → 𝔞.Φ.symm (B (𝔞.Φ x)) k = 0

/-- The compression `U* B U`. -/
noncomputable def cpU {Y Y' : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y'] [FiniteDimensional ℂ Y'] (U : Y →ₗᵢ[ℂ] Y') (B : Y' →L[ℂ] Y') :
    Y →L[ℂ] Y := iadj U ∘L B ∘L U.toContinuousLinearMap

theorem cpU_apply {Y Y' : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y'] [FiniteDimensional ℂ Y'] (U : Y →ₗᵢ[ℂ] Y') (B : Y' →L[ℂ] Y')
    (y : Y) : cpU U B y = iadj U (B (U y)) := rfl

theorem norm_cpU_le {Y Y' : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y'] [FiniteDimensional ℂ Y'] (U : Y →ₗᵢ[ℂ] Y') {B : Y' →L[ℂ] Y'}
    (hB : ‖B‖ ≤ 1) : ‖cpU U B‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [cpU_apply]
  refine (norm_iadj_le U _).trans ((B.le_of_opNorm_le hB _).trans ?_)
  rw [U.norm_map]

theorem Sub.mapsLU {𝔞 𝔟 : Arr h z φ s ϱ} {U : YSp A E 𝔞.K₀ D →ₗᵢ[ℂ] YSp A E 𝔟.K₀ D} (h1 : Sub 𝔞 𝔟 U)
    {B : YSp A E 𝔟.K₀ D →L[ℂ] YSp A E 𝔟.K₀ D} {p q : P'} (hB : MapsLU 𝔟 B p q) : MapsLU 𝔞 (cpU U B) p q := by
  intro x hx k hk
  obtain ⟨x', a1, a2⟩ := h1.lower (· ≤ p) x hx
  obtain ⟨x'', b1, b2⟩ := h1.upper (fun c => ¬ q ≤ c) (𝔟.Φ.symm (B (𝔟.Φ x'))) fun k' hk' =>
    hB x' a1 k' (not_not.1 hk')
  rw [ContinuousLinearEquiv.apply_symm_apply] at b2
  rw [cpU_apply, ← a2, b2, ContinuousLinearEquiv.symm_apply_apply]
  exact b1 k (not_not.2 hk)

/-! ### The enlarged array -/

section Lift

variable (𝔞 : Arr h z φ s ϱ) {M I J : Type} [Fintype M] [Fintype I] [Fintype J] {tyM : M → A × Om P}
  {j : (M → D) →ₗ[ℂ] YSp A E 𝔞.K₀ D} (hj : Typed h z 𝔞.ty₀ tyM j) (ρ : Option I → P') (γ : Option J → P')
  {a b : Option I × Option J → P'} (ha : ∀ q, ¬ a q ≤ γ q.2) (hb : ∀ q, ¬ ρ q.1 ≤ b q) {t : ℂ} (ht : t ≠ 0)

/-- The coordinates `Φ` as a linear equivalence on functions. -/
noncomputable abbrev Arr.Φr : (𝔞.K → D) ≃ₗ[ℂ] YSp A E 𝔞.K₀ D :=
  (WithLp.linearEquiv 2 ℂ (𝔞.K → D)).symm.trans 𝔞.Φ.toLinearEquiv

/-- The types of the new copies. -/
def lty (tyM : M → A × Om P) : LK 𝔞.K M I J → A × Om P :=
  Sum.elim 𝔞.ty (Sum.elim (fun q => tyM q.2) fun q => 𝔞.ty q.2)

/-- The types of the new copies in the complement of `E^A`. -/
def lty₀ (tyM : M → A × Om P) : LK₀ 𝔞.K 𝔞.K₀ M I J → A × Om P :=
  Sum.elim 𝔞.ty₀ (Sum.elim tyM (Sum.elim (fun q => tyM q.2) (Sum.elim (fun q => tyM q.2) fun q => 𝔞.ty q.2)))

theorem yLift_eq (x : PiLp 2 fun _ : LK 𝔞.K M I J => D) : yLift 𝔞.Φ j 𝔞.row 𝔞.col ρ γ ht x =
    famEquiv (lift 𝔞.Φr j 𝔞.row 𝔞.col ρ γ ht (crdEquiv x)) := rfl

theorem famEquiv_incl (y : YSp A E 𝔞.K₀ D) :
    (famEquiv (incl y) : YSp A E (LK₀ 𝔞.K 𝔞.K₀ M I J) D) = yInc A E 𝔞.K₀ D _ y := by
  refine congrArg (WithLp.toLp 2) (Prod.ext rfl (piLp_ext fun k => ?_))
  rcases k with k | k | k | k | k <;> rfl

theorem iadj_famEquiv (w : Fam 𝔞.K M I J D (YSp A E 𝔞.K₀ D)) :
    iadj (yInc A E 𝔞.K₀ D _) (famEquiv w : YSp A E (LK₀ 𝔞.K 𝔞.K₀ M I J) D) = w.1 := iadj_yInc _

include hj in
/-- The new coordinates respect the types. -/
theorem yLift_act (g : A × Om P → ℂ[X]) (x : PiLp 2 fun _ : LK 𝔞.K M I J => D) :
    yLift 𝔞.Φ j 𝔞.row 𝔞.col ρ γ ht (WithLp.toLp 2 fun k => aeval z (g (lty 𝔞 tyM k)) (x k)) =
      ac h z (lty₀ 𝔞 tyM) g (yLift 𝔞.Φ j 𝔞.row 𝔞.col ρ γ ht x) := by
  have h1 := lift_comm 𝔞.Φr j 𝔞.row 𝔞.col ρ γ ht (fun k => (aeval z (g (𝔞.ty k))).toLinearMap)
    (fun m => (aeval z (g (tyM m))).toLinearMap) (ac h z 𝔞.ty₀ g) (fun x => 𝔞.act g (WithLp.toLp 2 x))
    (fun x => hj g x) (crdEquiv x)
  rw [yLift_eq, yLift_eq]
  refine (congrArg famEquiv h1).trans ?_
  refine congrArg (WithLp.toLp 2) (Prod.ext rfl (piLp_ext fun k => ?_))
  rcases k with k | k | k | k | k <;> rfl

/-- **The enlarged array.** -/
noncomputable def liftArr : Arr h z φ s ϱ where
  K := LK 𝔞.K M I J
  ty := lty 𝔞 tyM
  row := Sum.elim 𝔞.row (Sum.elim (fun q => a q.1) fun q => ρ q.1.1)
  col := Sum.elim 𝔞.col (Sum.elim (fun q => γ q.1.2) fun q => b q.1)
  not_le := by
    rintro (k | k | k)
    · exact 𝔞.not_le k
    · exact ha k.1
    · exact hb k.1
  K₀ := LK₀ 𝔞.K 𝔞.K₀ M I J
  ty₀ := lty₀ 𝔞 tyM
  Φ := yLift 𝔞.Φ j 𝔞.row 𝔞.col ρ γ ht
  act_fst g x α := by
    rw [yLift_act 𝔞 hj]
    rfl
  act_snd g x k := by
    rw [yLift_act 𝔞 hj]
    rfl
  lower y L := by
    obtain ⟨x, h1, h2⟩ := 𝔞.lower y L
    obtain ⟨x', h3, h4, h5, h6⟩ := lift_lower 𝔞.Φr j 𝔞.row 𝔞.col ρ γ ht a (· ≤ L) (x := WithLp.ofLp x) h1
    refine ⟨crdEquiv.symm x', ?_, ?_⟩
    · rintro (k | k | k) hk
      · exact h4 k hk
      · exact h5 k.1 k.2 hk
      · exact h6 k.1 k.2 hk
    · rw [yLift_eq, LinearEquiv.apply_symm_apply, h3, famEquiv_incl]
      have h7 : (WithLp.toLp 2 (WithLp.toLp 2 fun α => selProj h s (φ α L) (y α), 0) :
          YSp A E (LK₀ 𝔞.K 𝔞.K₀ M I J) D) =
            yInc A E 𝔞.K₀ D _ (WithLp.toLp 2 (WithLp.toLp 2 fun α => selProj h s (φ α L) (y α), 0)) := by
        refine congrArg (WithLp.toLp 2) (Prod.ext rfl (piLp_ext fun k => ?_))
        rcases k with k | k <;> rfl
      rw [h7, ← map_sub, (yInc A E 𝔞.K₀ D _).norm_map]
      exact h2
  upper y L := by
    obtain ⟨w, h1, h2⟩ := 𝔞.upper y L
    refine ⟨yInc A E 𝔞.K₀ D _ w, fun x hx => ?_, ?_⟩
    · obtain ⟨x₀, h3, h4⟩ := lift_upper 𝔞.Φr j 𝔞.row 𝔞.col ρ γ ht (fun c => ¬ L ≤ c) (x := crdEquiv x)
        (fun k hk => hx (.inl k) (not_not.1 hk)) fun q m hq => hx (.inr (.inl (q, m))) (not_not.1 hq)
      rw [← inner_iadj, yLift_eq, iadj_famEquiv, h4]
      exact h1 (WithLp.toLp 2 x₀) fun k hk => h3 k (not_not.2 hk)
    · have h7 : (WithLp.toLp 2 (WithLp.toLp 2 fun α => y α - selProj h s (φ α L) (y α), 0) :
          YSp A E (LK₀ 𝔞.K 𝔞.K₀ M I J) D) =
            yInc A E 𝔞.K₀ D _ (WithLp.toLp 2 (WithLp.toLp 2 fun α => y α - selProj h s (φ α L) (y α), 0)) := by
        refine congrArg (WithLp.toLp 2) (Prod.ext rfl (piLp_ext fun k => ?_))
        rcases k with k | k <;> rfl
      rw [h7, ← map_sub, (yInc A E 𝔞.K₀ D _).norm_map]
      exact h2

theorem sub_liftArr : Sub 𝔞 (liftArr 𝔞 hj ρ γ ha hb ht) (yInc A E 𝔞.K₀ D _) where
  lower Q x hx := by
    obtain ⟨x', h3, h4, h5, h6⟩ := lift_lower 𝔞.Φr j 𝔞.row 𝔞.col ρ γ ht a Q (x := WithLp.ofLp x) hx
    refine ⟨crdEquiv.symm x', ?_, ?_⟩
    · rintro (k | k | k) hk
      · exact h4 k hk
      · exact h5 k.1 k.2 hk
      · exact h6 k.1 k.2 hk
    · change yLift 𝔞.Φ j 𝔞.row 𝔞.col ρ γ ht _ = _
      rw [yLift_eq, LinearEquiv.apply_symm_apply, h3, famEquiv_incl]
      rfl
  upper Q x hx := by
    obtain ⟨x₀, h3, h4⟩ := lift_upper 𝔞.Φr j 𝔞.row 𝔞.col ρ γ ht Q (x := crdEquiv x)
      (fun k hk => hx (.inl k) hk) fun q m hq => hx (.inr (.inl (q, m))) hq
    exact ⟨WithLp.toLp 2 x₀, h3,
      (iadj_famEquiv 𝔞 (lift 𝔞.Φr j 𝔞.row 𝔞.col ρ γ ht (crdEquiv x))).trans h4⟩
  act g y := by
    refine congrArg (WithLp.toLp 2) (Prod.ext rfl (piLp_ext fun k => ?_))
    rcases k with k | k
    · rfl
    · exact (map_zero _).symm
  base y := by
    refine congrArg (WithLp.toLp 2) (Prod.ext rfl (piLp_ext fun k => ?_))
    rcases k with k | k <;> rfl

end Lift

/-! ### Lemma 3.2 -/

theorem exists_bd {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] (L : V →ₗ[ℂ] W) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ‖L x‖ ≤ c * ‖x‖ :=
  ⟨‖LinearMap.toContinuousLinearMap L‖, norm_nonneg _, (LinearMap.toContinuousLinearMap L).le_opNorm⟩

theorem exists_option_equiv (T : Type) [Fintype T] [Nonempty T] :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Option I ≃ T) :=
  ⟨Fin (Fintype.card T - 1), inferInstance, ⟨Fintype.equivOfCardEq (by
    have : 0 < Fintype.card T := Fintype.card_pos
    rw [Fintype.card_option, Fintype.card_fin]
    omega)⟩⟩

/-- **The estimate for the enlarged array.** The constant does not depend on `t`. -/
theorem liftArr_est (𝔞 : Arr h z φ s ϱ) {M I J : Type} [Fintype M] [Fintype I] [Fintype J] {tyM : M → A × Om P}
    {j : (M → D) →ₗ[ℂ] YSp A E 𝔞.K₀ D} (hj : Typed h z 𝔞.ty₀ tyM j) (ρ : Option I → P') (γ : Option J → P')
    {a b : Option I × Option J → P'} (ha : ∀ q, ¬ a q ≤ γ q.2) (hb : ∀ q, ¬ ρ q.1 ≤ b q) (hγ : Cols 𝔞.col γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℂ} (ht : t ≠ 0), ‖t‖ ≤ 1 → ∀ B, ‖B‖ ≤ 1 → ∀ σ : Set (Option I),
      (∀ k, ∃ r ∈ σ, ρ r = 𝔞.row k) → (∀ r ∈ σ, ∀ c, MapsLU (liftArr 𝔞 hj ρ γ ha hb ht) B (a (r, c)) (b (r, c))) →
      ∀ x : M → D, ∃ x', ‖cpU (yInc A E 𝔞.K₀ D _) B (j x) - j x'‖ ≤ C * ‖t‖ * ‖x‖ := by
  obtain ⟨c₁, hc₁, h1⟩ := exists_bd (𝔞.Φr : (𝔞.K → D) →ₗ[ℂ] YSp A E 𝔞.K₀ D)
  obtain ⟨c₂, hc₂, h2⟩ := exists_bd (𝔞.Φr.symm : YSp A E 𝔞.K₀ D →ₗ[ℂ] (𝔞.K → D))
  obtain ⟨c₃, hc₃, h3⟩ := exists_bd j
  obtain ⟨F, hF⟩ : ∃ F : Fam 𝔞.K M I J D (YSp A E 𝔞.K₀ D) ≃ₗ[ℂ] YSp A E (LK₀ 𝔞.K 𝔞.K₀ M I J) D, F = famEquiv :=
    ⟨_, rfl⟩
  obtain ⟨c₄, hc₄, h4⟩ := exists_bd F.toLinearMap
  obtain ⟨c₅, hc₅, h5⟩ := exists_bd F.symm.toLinearMap
  obtain ⟨C, hC, hest⟩ := lift_est 𝔞.Φr j 𝔞.row 𝔞.col ρ γ hc₁ hc₂ hc₃ h1 h2 h3 hγ (mul_nonneg hc₅ hc₄)
  refine ⟨C, hC, fun {t} ht ht1 B hB σ hσ hmaps x => ?_⟩
  obtain ⟨x', hx'⟩ := hest ht ht1 (F.symm.toLinearMap ∘ₗ B.toLinearMap ∘ₗ F.toLinearMap) (fun w => by
    refine (h5 _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((B.le_of_opNorm_le hB _).trans ?_) hc₅
    rw [one_mul]
    exact h4 w) σ hσ (fun r hr c u hu => by
      have e1 := hmaps r hr c (crdEquiv.symm (0, u, 0)) ?_
      · refine funext fun k => ?_
        have e2 := e1 (.inr (.inr ((r, c), k))) le_rfl
        have e3 : (liftArr 𝔞 hj ρ γ ha hb ht).Φ (crdEquiv.symm (0, u, 0)) =
            F (lift 𝔞.Φr j 𝔞.row 𝔞.col ρ γ ht (0, u, 0)) := by
          rw [hF]
          change yLift 𝔞.Φ j 𝔞.row 𝔞.col ρ γ ht _ = _
          rw [yLift_eq, LinearEquiv.apply_symm_apply]
        rw [e3] at e2
        have e4 : ∀ y, (liftArr 𝔞 hj ρ γ ha hb ht).Φ.symm y =
            crdEquiv.symm ((lift 𝔞.Φr j 𝔞.row 𝔞.col ρ γ ht).symm (F.symm y)) := fun y => by
          rw [hF]
          rfl
        rw [e4] at e2
        exact e2
      · rintro (k | k | k) hk
        · rfl
        · exact congrFun (hu k.1 fun h => hk (h ▸ le_rfl)) k.2
        · rfl) x
  refine ⟨x', ?_⟩
  have e5 : cpU (yInc A E 𝔞.K₀ D _) B (j x) = (F.symm (B (F (incl (j x))))).1 := by
    have e6 : ∀ w : YSp A E (LK₀ 𝔞.K 𝔞.K₀ M I J) D, iadj (yInc A E 𝔞.K₀ D _) w = (F.symm w).1 := fun w => by
      have e7 := iadj_famEquiv 𝔞 (F.symm w)
      rwa [← hF, LinearEquiv.apply_symm_apply] at e7
    have e7 : F (incl (j x)) = yInc A E 𝔞.K₀ D _ (j x) := by rw [hF, famEquiv_incl]
    rw [e7]
    exact e6 _
  rw [e5]
  exact hx'

/-- **Lemma 3.2.** -/
theorem exists_lift_arr (𝔞 : Arr h z φ s ϱ) (hK : Nonempty 𝔞.K) {M : Type} [Fintype M] {tyM : M → A × Om P}
    {j : (M → D) →ₗ[ℂ] YSp A E 𝔞.K₀ D} (hj : Typed h z 𝔞.ty₀ tyM j) {I₀ J₀ I₁ J₁ : Set P'}
    (hrow : ∀ k, 𝔞.row k ∈ I₀) (hcol : ∀ k, 𝔞.col k ∈ J₀) (hI : I₀ ⊆ I₁) (hJ : J₀ ⊆ J₁) {𝔉 : Set (Set (P' × P'))}
    (h𝔉 : 𝔉.Nonempty) (hw : ∀ T ∈ 𝔉, ∀ i ∈ I₀, ∀ c ∈ J₀, ∃ p ∈ T, ¬ i ≤ p.2 ∧ ¬ p.1 ≤ c ∧ p.1 ∈ I₁ ∧ p.2 ∈ J₁)
    {δ : ℝ} (hδ : 0 < δ) : ∃ (𝔟 : Arr h z φ s ϱ) (U : YSp A E 𝔞.K₀ D →ₗᵢ[ℂ] YSp A E 𝔟.K₀ D), Sub 𝔞 𝔟 U ∧
      Nonempty 𝔟.K ∧ (∀ k, 𝔟.row k ∈ I₁) ∧ (∀ k, 𝔟.col k ∈ J₁) ∧ ∀ T ∈ 𝔉, ∀ B, ‖B‖ ≤ 1 →
        (∀ p ∈ T, MapsLU 𝔟 B p.1 p.2) → ∀ x : M → D, ∃ x', ‖cpU U B (j x) - j x'‖ ≤ δ * ‖x‖ := by
  -- the index sets
  have _ : Nonempty ({i // ∃ k, 𝔞.row k = i} × 𝔉) := ⟨⟨⟨_, hK.some, rfl⟩, ⟨_, h𝔉.some_mem⟩⟩⟩
  have _ : Nonempty {c // ∃ k, 𝔞.col k = c} := ⟨⟨_, hK.some, rfl⟩⟩
  obtain ⟨I, _, ⟨e⟩⟩ := exists_option_equiv ({i // ∃ k, 𝔞.row k = i} × 𝔉)
  obtain ⟨J, _, ⟨f⟩⟩ := exists_option_equiv {c // ∃ k, 𝔞.col k = c}
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Option I → P', ρ = fun r => ((e r).1 : P') := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Option J → P', γ = fun c => ((f c) : P') := ⟨_, rfl⟩
  have hρ' : ∀ r, ∃ k, 𝔞.row k = ρ r := fun r => hρ ▸ (e r).1.2
  have hγ' : ∀ c, ∃ k, 𝔞.col k = γ c := fun c => hγ ▸ (f c).2
  have hcols : Cols 𝔞.col γ := by
    refine ⟨fun c c' h => f.injective (Subtype.ext ?_), fun k => ⟨f.symm ⟨_, k, rfl⟩, ?_⟩⟩
    · rwa [hγ] at h
    · rw [hγ]
      exact congrArg Subtype.val (f.apply_symm_apply _)
  choose p hp1 hp2 hp3 hp4 hp5 using fun q : Option I × Option J => hw (e q.1).2 (e q.1).2.2 (ρ q.1)
    (by obtain ⟨k, hk⟩ := hρ' q.1; exact hk ▸ hrow k) (γ q.2) (by obtain ⟨k, hk⟩ := hγ' q.2; exact hk ▸ hcol k)
  obtain ⟨C, hC, hest⟩ := liftArr_est 𝔞 hj ρ γ (a := fun q => (p q).1) (b := fun q => (p q).2) hp3 hp2 hcols
  -- the parameter
  obtain ⟨t, ht0, ht1, ht2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ C * t ≤ δ := by
    refine ⟨min 1 (δ / (C + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h1 := min_le_right 1 (δ / (C + 1))
    have h2 : 0 < min 1 (δ / (C + 1)) := lt_min one_pos (by positivity)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have ht : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
  refine ⟨liftArr 𝔞 hj ρ γ hp3 hp2 ht, _, sub_liftArr 𝔞 hj ρ γ hp3 hp2 ht, ⟨.inl hK.some⟩, ?_, ?_,
    fun T hT B hB hmaps x => ?_⟩
  · rintro (k | k | k)
    · exact hI (hrow k)
    · exact hp4 k.1
    · obtain ⟨k', hk'⟩ := hρ' k.1.1
      exact hI (show ρ k.1.1 ∈ I₀ from hk' ▸ hrow k')
  · rintro (k | k | k)
    · exact hJ (hcol k)
    · obtain ⟨k', hk'⟩ := hγ' k.1.2
      exact hJ (show γ k.1.2 ∈ J₀ from hk' ▸ hcol k')
    · exact hp5 k.1
  · obtain ⟨x', hx'⟩ := hest ht (by rwa [htn]) B hB {r | (e r).2 = ⟨T, hT⟩} (fun k => by
      refine ⟨e.symm (⟨_, k, rfl⟩, ⟨T, hT⟩), ?_, ?_⟩
      · change (e (e.symm _)).2 = _
        rw [e.apply_symm_apply]
      · rw [hρ]
        dsimp only
        rw [e.apply_symm_apply]) (fun r hr c => hmaps _ (by
        have h1 := hp1 (r, c)
        have h2 : (e r).2 = ⟨T, hT⟩ := hr
        dsimp only at h1
        rwa [h2] at h1)) x
    refine ⟨x', hx'.trans ?_⟩
    rw [htn]
    exact mul_le_mul_of_nonneg_right ht2 (norm_nonneg x)

end Arrays

end FinInv.CompLat
