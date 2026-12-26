import FinInv.CompLatLabels

/-!
# The space `E'` of the step

The space `E'` of Proposition 4.6 of T. S. Tomar, "Compact lattices of invariant subspaces", version 3, without the
summand that the paper needs only for the commutant and for the reducing subspaces. For the commutant a summand is added
in `FinInv/CompLatNSpace.lean`.

Let `Φ : W → Y` be the coordinates of an array over `P'`, where `W = D^K` is the orthogonal sum of the copies `k ∈ K`
with rows `row k` and columns `col k`. Let `F` be a space with two isometries `e σ : W → F`, `σ ∈ {false, true}`, with
orthogonal ranges. The space `E'` has the blocks `F_p`, `p ∈ Ω(P')`, that is, it is the linear space `G = F^Ω(P')`,
with another norm. For `f ∈ G` let `u σ f p ∈ W` be the component of `f p` in the range of `e σ`, and
* `cc u = ∑_p C_{p.2} (u p)`, where `C_j` keeps the copies in the column `j`;
* `rr x p = R_{p.1} x`, where `R_i` keeps the copies in the row `i`. So `cc (rr x) = x`. The norm of `f` in `E'` is
  given by `‖f‖² = ∑_σ (‖Φ (cc u_σ)‖² + λ_σ² |u_σ - rr (cc u_σ)|²) + |rest|²`, where `rest` is the component
  orthogonal to the ranges of the `e σ`. This is the norm (4.3) of the paper on the two summands. It is realized by an
  injective linear map `glue` of `G` into an orthogonal sum of Hilbert spaces, and `E'` is its range (`GSp`, `gl`).

* `norm_gl_le`: a bound for the norm that uses the parts separately.
* `jj σ : Y → E'`, `y ↦ (e σ (R_{p.1} Φ⁻¹ y))_p`: two isometries with orthogonal ranges (`jj_orth`).

The main step of part (d) is `exists_block` in `FinInv/CompLatBlock.lean`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Q81 ISP.Base41 Classical

section Masks

variable {K D : Type} [Fintype K] [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- The projection onto the copies with the property `P`. -/
noncomputable def msk (P : K → Prop) : (PiLp 2 fun _ : K => D) →ₗ[ℂ] PiLp 2 fun _ : K => D where
  toFun x := WithLp.toLp 2 fun k => if P k then x k else 0
  map_add' x y := WithLp.ofLp_injective 2 (funext fun k => by
    change (if P k then x k + y k else 0) = (if P k then x k else 0) + if P k then y k else 0
    split_ifs
    · rfl
    · rw [add_zero])
  map_smul' c x := WithLp.ofLp_injective 2 (funext fun k => by
    change (if P k then c • x k else 0) = c • if P k then x k else 0
    split_ifs
    · rfl
    · rw [smul_zero])

theorem msk_apply (P : K → Prop) (x : PiLp 2 fun _ : K => D) (k : K) : msk P x k = if P k then x k else 0 := rfl

theorem piLp_ext {ι F : Type*} {x y : PiLp 2 fun _ : ι => F} (h : ∀ i, x i = y i) : x = y :=
  WithLp.ofLp_injective 2 (funext h)

theorem piLp_sum_apply {ι ι' F : Type*} [NormedAddCommGroup F] (t : Finset ι') (f : ι' → PiLp 2 fun _ : ι => F)
    (i : ι) : (∑ j ∈ t, f j) i = ∑ j ∈ t, f j i := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    rfl

theorem norm_msk_le (P : K → Prop) (x : PiLp 2 fun _ : K => D) : ‖msk P x‖ ≤ ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [msk_apply]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- The decomposition of a vector by the values of a function on the copies. -/
theorem sum_msk {ι : Type} [Fintype ι] (q : K → ι) (x : PiLp 2 fun _ : K => D) : ∑ i, msk (fun k => q k = i) x = x := by
  refine piLp_ext fun k => ?_
  rw [piLp_sum_apply, Finset.sum_eq_single (q k)]
  · exact ite_eq_left rfl
  · exact fun i _ hi => ite_eq_right fun h => hi h.symm
  · exact fun h => absurd (Finset.mem_univ _) h

end Masks

section Glue

variable {P' : Type} [Lattice P'] [BoundedOrder P'] [Fintype P'] {K D Y F : Type} [Fintype K] [NormedAddCommGroup D]
  [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [FiniteDimensional ℂ Y] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  (row col : K → P') (Φ : (PiLp 2 fun _ : K => D) ≃L[ℂ] Y) (e : Bool → (PiLp 2 fun _ : K => D) →ₗᵢ[ℂ] F)
  (lam : Bool → ℝ)

/-- The linear space of the blocks, with the norm of the orthogonal sum. -/
abbrev GB (P' F : Type) [Lattice P'] [Fintype P'] [NormedAddCommGroup F] : Type := PiLp 2 fun _ : Om P' => F

/-- The vectors with components in `D^K`. -/
abbrev WB (P' K D : Type) [Lattice P'] [Fintype P'] [Fintype K] [NormedAddCommGroup D] : Type :=
  PiLp 2 fun _ : Om P' => PiLp 2 fun _ : K => D

/-- The components in the range of `e σ`. -/
noncomputable def uu (σ : Bool) : GB P' F →ₗ[ℂ] WB P' K D where
  toFun f := WithLp.toLp 2 fun p => iadj (e σ) (f p)
  map_add' f g := piLp_ext fun p => map_add (iadj (e σ)) (f p) (g p)
  map_smul' c f := piLp_ext fun p => map_smul (iadj (e σ)) c (f p)

/-- `cc u = ∑_p C_{p.2} (u p)`. -/
noncomputable def cc : WB P' K D →ₗ[ℂ] PiLp 2 fun _ : K => D where
  toFun u := ∑ p : Om P', msk (fun k => col k = p.1.2) (u p)
  map_add' u u' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => map_add (msk _) (u p) (u' p)
  map_smul' c u := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => map_smul (msk _) c (u p)

/-- `rr x p = R_{p.1} x`. -/
noncomputable def rr : (PiLp 2 fun _ : K => D) →ₗ[ℂ] WB P' K D where
  toFun x := WithLp.toLp 2 fun p => msk (fun k => row k = p.1.1) x
  map_add' x y := piLp_ext fun _ => map_add (msk _) x y
  map_smul' c x := piLp_ext fun _ => map_smul (msk _) c x

/-- The component orthogonal to the ranges of the `e σ`. -/
noncomputable def rst : GB P' F →ₗ[ℂ] GB P' F where
  toFun f := WithLp.toLp 2 fun p => f p - ∑ σ, e σ (iadj (e σ) (f p))
  map_add' f g := piLp_ext fun p => by
    change f p + g p - ∑ σ, e σ (iadj (e σ) (f p + g p)) = _
    simp only [map_add, Finset.sum_add_distrib]
    exact add_sub_add_comm _ _ _ _
  map_smul' c f := piLp_ext fun p => by
    change c • f p - ∑ σ, e σ (iadj (e σ) (c • f p)) = c • (f p - ∑ σ, e σ (iadj (e σ) (f p)))
    simp only [map_smul, ← Finset.smul_sum, smul_sub]

/-- The part of `u` that is small. -/
noncomputable def ww (σ : Bool) (f : GB P' F) : WB P' K D := uu e σ f - rr row (cc col (uu e σ f))

/-- One of the two first summands of the large orthogonal sum. -/
def Amb₁ (P' K D Y : Type) [Lattice P'] [Fintype P'] [Fintype K] [NormedAddCommGroup D] [NormedAddCommGroup Y] : Type :=
  WithLp 2 (Y × WB P' K D)

noncomputable instance : NormedAddCommGroup (Amb₁ P' K D Y) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (Y × WB P' K D)))

noncomputable instance : InnerProductSpace ℂ (Amb₁ P' K D Y) :=
  inferInstanceAs (InnerProductSpace ℂ (WithLp 2 (Y × WB P' K D)))

instance : FiniteDimensional ℂ (Amb₁ P' K D Y) := inferInstanceAs (FiniteDimensional ℂ (WithLp 2 (Y × WB P' K D)))

/-- The large orthogonal sum. -/
def Amb (P' K D Y F : Type) [Lattice P'] [Fintype P'] [Fintype K] [NormedAddCommGroup D] [NormedAddCommGroup Y]
    [NormedAddCommGroup F] : Type :=
  WithLp 2 ((PiLp 2 fun _ : Bool => Amb₁ P' K D Y) × GB P' F)

noncomputable instance : NormedAddCommGroup (Amb P' K D Y F) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 ((PiLp 2 fun _ : Bool => Amb₁ P' K D Y) × GB P' F)))

noncomputable instance : InnerProductSpace ℂ (Amb P' K D Y F) :=
  inferInstanceAs (InnerProductSpace ℂ (WithLp 2 ((PiLp 2 fun _ : Bool => Amb₁ P' K D Y) × GB P' F)))

instance : FiniteDimensional ℂ (Amb P' K D Y F) :=
  inferInstanceAs (FiniteDimensional ℂ (WithLp 2 ((PiLp 2 fun _ : Bool => Amb₁ P' K D Y) × GB P' F)))

/-- The element of the large orthogonal sum with given parts. -/
def amb (y : Bool → Y) (w : Bool → WB P' K D) (g : GB P' F) : Amb P' K D Y F :=
  WithLp.toLp 2 (WithLp.toLp 2 fun σ => WithLp.toLp 2 (y σ, w σ), g)

theorem amb_eq_zero {y : Bool → Y} {w : Bool → WB P' K D} {g : GB P' F} (h : amb y w g = 0) :
    (∀ σ, y σ = 0) ∧ (∀ σ, w σ = 0) ∧ g = 0 := by
  have h1 := congrArg (fun x : WithLp 2 ((PiLp 2 fun _ : Bool => WithLp 2 (Y × WB P' K D)) × GB P' F) => x.fst) h
  have h2 := congrArg (fun x : WithLp 2 ((PiLp 2 fun _ : Bool => WithLp 2 (Y × WB P' K D)) × GB P' F) => x.snd) h
  have h3 : ∀ σ, (WithLp.toLp 2 (y σ, w σ) : WithLp 2 (Y × WB P' K D)) = 0 := fun σ =>
    congrArg (fun x : PiLp 2 fun _ : Bool => WithLp 2 (Y × WB P' K D) => x σ) h1
  exact ⟨fun σ => congrArg (fun x : WithLp 2 (Y × WB P' K D) => x.fst) (h3 σ),
    fun σ => congrArg (fun x : WithLp 2 (Y × WB P' K D) => x.snd) (h3 σ), h2⟩

theorem inner_amb (y y' : Bool → Y) (w w' : Bool → WB P' K D) (g g' : GB P' F) :
    inner ℂ (amb y w g) (amb y' w' g') = ∑ σ, (inner ℂ (y σ) (y' σ) + inner ℂ (w σ) (w' σ)) + inner ℂ g g' := by
  refine (WithLp.prod_inner_apply _ _).trans (congrArg₂ (· + ·) ((PiLp.inner_apply _ _).trans
    (Finset.sum_congr rfl fun σ _ => ?_)) rfl)
  exact WithLp.prod_inner_apply (WithLp.toLp 2 (y σ, w σ) : WithLp 2 (Y × WB P' K D)) (WithLp.toLp 2 (y' σ, w' σ))

theorem norm_sq_amb (y : Bool → Y) (w : Bool → WB P' K D) (g : GB P' F) :
    ‖amb y w g‖ ^ 2 = ∑ σ, (‖y σ‖ ^ 2 + ‖w σ‖ ^ 2) + ‖g‖ ^ 2 := by
  refine (WithLp.prod_norm_sq_eq_of_L2 _).trans (congrArg₂ (· + ·) ((PiLp.norm_sq_eq_of_L2 _ _).trans
    (Finset.sum_congr rfl fun σ _ => ?_)) rfl)
  exact WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (y σ, w σ) : WithLp 2 (Y × WB P' K D))

/-- The map of `G` into the large orthogonal sum. -/
noncomputable def glue : GB P' F →ₗ[ℂ] Amb P' K D Y F where
  toFun f := amb (fun σ => Φ (cc col (uu e σ f))) (fun σ => (lam σ : ℂ) • ww row col e σ f) (rst e f)
  map_add' f g := by
    have h1 : ∀ σ, ww row col e σ (f + g) = ww row col e σ f + ww row col e σ g := fun σ => by
      unfold ww
      rw [map_add, map_add, map_add, add_sub_add_comm]
    simp only [h1, map_add, smul_add]
    rfl
  map_smul' c f := by
    have h1 : ∀ σ, ww row col e σ (c • f) = c • ww row col e σ f := fun σ => by
      unfold ww
      rw [map_smul, map_smul, map_smul, smul_sub]
    simp only [h1, map_smul, smul_comm _ c]
    rfl

variable {row col e lam}

theorem uu_apply (σ : Bool) (f : GB P' F) (p : Om P') : uu e σ f p = iadj (e σ) (f p) := rfl

theorem rst_apply (f : GB P' F) (p : Om P') : rst e f p = f p - ∑ σ, e σ (iadj (e σ) (f p)) := rfl

theorem cc_apply (u : WB P' K D) : cc col u = ∑ p : Om P', msk (fun k => col k = p.1.2) (u p) := rfl

theorem rr_apply (x : PiLp 2 fun _ : K => D) (p : Om P') : rr row x p = msk (fun k => row k = p.1.1) x := rfl

theorem cc_coord (u : WB P' K D) (k : K) : cc col u k = ∑ p : Om P', if col k = p.1.2 then u p k else 0 := by
  rw [cc_apply, piLp_sum_apply]
  rfl

theorem cc_rr (hrc : ∀ k, ¬ row k ≤ col k) (x : PiLp 2 fun _ : K => D) : cc col (rr row x) = x := by
  refine piLp_ext fun k => ?_
  rw [cc_coord, Finset.sum_eq_single (⟨(row k, col k), hrc k⟩ : Om P')]
  · rw [ite_eq_left rfl]
    exact ite_eq_left rfl
  · intro p _ hp
    split_ifs with h1
    · refine ite_eq_right fun h2 => hp ?_
      exact Subtype.ext (Prod.ext h2.symm h1.symm)
    · rfl
  · exact fun h => absurd (Finset.mem_univ _) h

variable (lam) in
theorem glue_injective (hlam : ∀ σ, lam σ ≠ 0) : Function.Injective (glue row col Φ e lam) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  obtain ⟨g1, g2, h2⟩ := amb_eq_zero hf
  have h1 : ∀ σ, uu e σ f = 0 := fun σ => by
    have h4 : cc col (uu e σ f) = 0 := Φ.map_eq_zero_iff.1 (g1 σ)
    have h5 : ww row col e σ f = 0 :=
      (smul_eq_zero.1 (g2 σ)).resolve_left (Complex.ofReal_ne_zero.2 (hlam σ))
    unfold ww at h5
    rwa [h4, map_zero, sub_zero] at h5
  refine piLp_ext fun p => ?_
  have h3 : rst e f p = f p := by
    rw [rst_apply]
    have h4 : ∀ σ, iadj (e σ) (f p) = 0 := fun σ => congrArg (fun u : WB P' K D => u p) (h1 σ)
    simp only [h4, map_zero, Finset.sum_const_zero, sub_zero]
  rw [← h3, h2]

variable (row col e lam)

/-- The space `E'`. -/
def GSp : Type := ↥(LinearMap.range (glue row col Φ e lam))

noncomputable instance : NormedAddCommGroup (GSp row col Φ e lam) :=
  inferInstanceAs (NormedAddCommGroup ↥(LinearMap.range (glue row col Φ e lam)))

noncomputable instance : InnerProductSpace ℂ (GSp row col Φ e lam) :=
  inferInstanceAs (InnerProductSpace ℂ ↥(LinearMap.range (glue row col Φ e lam)))

instance : FiniteDimensional ℂ (GSp row col Φ e lam) :=
  inferInstanceAs (FiniteDimensional ℂ ↥(LinearMap.range (glue row col Φ e lam)))

variable {lam}

/-- The identification of the linear space of the blocks with `E'`. -/
noncomputable def gl (hlam : ∀ σ, lam σ ≠ 0) : GB P' F ≃L[ℂ] GSp row col Φ e lam :=
  (show GB P' F ≃ₗ[ℂ] GSp row col Φ e lam from
    LinearEquiv.ofInjective _ (glue_injective Φ lam hlam)).toContinuousLinearEquiv

variable {row col e} (hlam : ∀ σ, lam σ ≠ 0)

/-- The inner product of `E'`. -/
theorem inner_gl (f g : GB P' F) : inner ℂ (gl row col Φ e hlam f) (gl row col Φ e hlam g) =
    ∑ σ, (inner ℂ (Φ (cc col (uu e σ f))) (Φ (cc col (uu e σ g))) +
      (lam σ : ℂ) * (lam σ * inner ℂ (ww row col e σ f) (ww row col e σ g))) + inner ℂ (rst e f) (rst e g) := by
  refine (inner_amb _ _ _ _ _ _).trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun σ _ => ?_) rfl)
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- The norm of `E'`. -/
theorem norm_sq_gl (f : GB P' F) : ‖gl row col Φ e hlam f‖ ^ 2 =
    ∑ σ, (‖Φ (cc col (uu e σ f))‖ ^ 2 + lam σ ^ 2 * ‖ww row col e σ f‖ ^ 2) + ‖rst e f‖ ^ 2 := by
  refine (norm_sq_amb _ _ _).trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun σ _ => ?_) rfl)
  rw [norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

theorem norm_cc_le (σ : Bool) (f : GB P' F) : ‖Φ (cc col (uu e σ f))‖ ≤ ‖gl row col Φ e hlam f‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_gl]
  have h1 := Finset.single_le_sum (f := fun σ => ‖Φ (cc col (uu e σ f))‖ ^ 2 + lam σ ^ 2 * ‖ww row col e σ f‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ σ)
  have h2 : 0 ≤ lam σ ^ 2 * ‖ww row col e σ f‖ ^ 2 := by positivity
  have h3 : 0 ≤ ‖rst e f‖ ^ 2 := by positivity
  linarith

theorem norm_ww_le (σ : Bool) (f : GB P' F) : |lam σ| * ‖ww row col e σ f‖ ≤ ‖gl row col Φ e hlam f‖ := by
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_gl, mul_pow, sq_abs]
  have h1 := Finset.single_le_sum (f := fun σ => ‖Φ (cc col (uu e σ f))‖ ^ 2 + lam σ ^ 2 * ‖ww row col e σ f‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ σ)
  have h2 : 0 ≤ ‖Φ (cc col (uu e σ f))‖ ^ 2 := by positivity
  have h3 : 0 ≤ ‖rst e f‖ ^ 2 := by positivity
  linarith

/-- A bound for the norm that uses the parts separately. -/
theorem norm_gl_le {c : ℝ} (hc : 0 ≤ c) {f g : GB P' F}
    (h1 : ∀ σ, ‖Φ (cc col (uu e σ g))‖ ≤ c * ‖Φ (cc col (uu e σ f))‖)
    (h2 : ∀ σ, ‖ww row col e σ g‖ ≤ c * ‖ww row col e σ f‖) (h3 : ‖rst e g‖ ≤ c * ‖rst e f‖) :
    ‖gl row col Φ e hlam g‖ ≤ c * ‖gl row col Φ e hlam f‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, norm_sq_gl, norm_sq_gl, mul_add, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun σ _ => ?_) ?_
  · have e1 := pow_le_pow_left₀ (norm_nonneg _) (h1 σ) 2
    have e2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h2 σ) 2) (sq_nonneg (lam σ))
    rw [mul_pow] at e1 e2
    linarith
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2

/-! ### The isometries `jj` -/

variable (horth : ∀ x y, inner ℂ (e false x) (e true y) = 0)
include horth

theorem iadj_e (σ σ' : Bool) (x : PiLp 2 fun _ : K => D) : iadj (e σ) (e σ' x) = if σ = σ' then x else 0 := by
  have h1 : ∀ x y, inner ℂ (e true x) (e false y) = 0 := fun x y => by
    rw [← inner_conj_symm, horth, map_zero]
  refine ext_inner_left ℂ fun y => ?_
  rw [inner_iadj]
  cases σ <;> cases σ'
  · rw [ite_eq_left rfl, (e false).inner_map_map]
  · rw [ite_eq_right (by decide), inner_zero_right, horth]
  · rw [ite_eq_right (by decide), inner_zero_right, h1]
  · rw [ite_eq_left rfl, (e true).inner_map_map]

/-- The vector of `G` with the components `e σ (u p)`. -/
noncomputable def ee (e : Bool → (PiLp 2 fun _ : K => D) →ₗᵢ[ℂ] F) (σ : Bool) : WB P' K D →ₗ[ℂ] GB P' F where
  toFun u := WithLp.toLp 2 fun p => e σ (u p)
  map_add' u u' := piLp_ext fun p => map_add (e σ) (u p) (u' p)
  map_smul' c u := piLp_ext fun p => map_smul (e σ) c (u p)

theorem uu_ee (σ σ' : Bool) (u : WB P' K D) : uu e σ (ee e σ' u) = if σ = σ' then u else 0 := by
  refine piLp_ext fun p => ?_
  rw [uu_apply]
  refine (iadj_e horth σ σ' (u p)).trans ?_
  split_ifs <;> rfl

theorem rst_ee (σ : Bool) (u : WB P' K D) : rst e (ee e σ u) = 0 := by
  refine piLp_ext fun p => ?_
  rw [rst_apply]
  change e σ (u p) - ∑ σ', e σ' (iadj (e σ') (e σ (u p))) = 0
  rw [Finset.sum_eq_single σ]
  · rw [iadj_e horth, ite_eq_left rfl, sub_self]
  · intro σ' _ h1
    rw [iadj_e horth, ite_eq_right h1, map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The inner product with a vector in the range of `ee`. -/
theorem inner_gl_ee (σ : Bool) (u : WB P' K D) (g : GB P' F) :
    inner ℂ (gl row col Φ e hlam (ee e σ u)) (gl row col Φ e hlam g) =
      inner ℂ (Φ (cc col u)) (Φ (cc col (uu e σ g))) +
        (lam σ : ℂ) * (lam σ * inner ℂ (u - rr row (cc col u)) (ww row col e σ g)) := by
  have h1 : ∀ σ', ww row col e σ' (ee e σ u) = if σ' = σ then u - rr row (cc col u) else 0 := fun σ' => by
    unfold ww
    rw [uu_ee horth]
    split_ifs
    · rfl
    · rw [map_zero, map_zero, sub_zero]
  rw [inner_gl, rst_ee horth, inner_zero_left, add_zero, Finset.sum_eq_single σ]
  · rw [uu_ee horth, h1, ite_eq_left rfl, ite_eq_left rfl]
  · intro σ' _ h2
    rw [uu_ee horth, h1, ite_eq_right h2, ite_eq_right h2, map_zero, map_zero, inner_zero_left, inner_zero_left,
      mul_zero, mul_zero, add_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

variable (hrc : ∀ k, ¬ row k ≤ col k)
include hrc

/-- The inner product with the vector `(e σ (R_{p.1} x))_p`. -/
theorem inner_gl_rr (σ : Bool) (x : PiLp 2 fun _ : K => D) (g : GB P' F) :
    inner ℂ (gl row col Φ e hlam (ee e σ (rr row x))) (gl row col Φ e hlam g) =
      inner ℂ (Φ x) (Φ (cc col (uu e σ g))) := by
  rw [inner_gl_ee Φ hlam horth, cc_rr hrc, sub_self, inner_zero_left, mul_zero, mul_zero, add_zero]

/-- The isometry `jj σ` of `Y` into `E'`. -/
noncomputable def jj (σ : Bool) : Y →ₗᵢ[ℂ] GSp row col Φ e lam where
  toFun y := gl row col Φ e hlam (ee e σ (rr row (Φ.symm y)))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [map_smul, RingHom.id_apply]
  norm_map' y := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 := inner_gl_rr Φ hlam horth hrc σ (Φ.symm y) (ee e σ (rr row (Φ.symm y)))
    rw [uu_ee horth, ite_eq_left rfl, cc_rr hrc, ContinuousLinearEquiv.apply_symm_apply] at h1
    have h2 := congrArg (RCLike.re : ℂ → ℝ) h1
    rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2

theorem jj_apply (σ : Bool) (y : Y) :
    jj Φ hlam horth hrc σ y = gl row col Φ e hlam (ee e σ (rr row (Φ.symm y))) := rfl

theorem inner_jj (σ : Bool) (y : Y) (g : GB P' F) :
    inner ℂ (jj Φ hlam horth hrc σ y) (gl row col Φ e hlam g) = inner ℂ y (Φ (cc col (uu e σ g))) := by
  rw [jj_apply, inner_gl_rr Φ hlam horth hrc, ContinuousLinearEquiv.apply_symm_apply]

theorem iadj_jj (σ : Bool) (g : GB P' F) :
    iadj (jj Φ hlam horth hrc σ) (gl row col Φ e hlam g) = Φ (cc col (uu e σ g)) :=
  ext_inner_left ℂ fun y => by rw [inner_iadj, inner_jj]

theorem jj_orth (y y' : Y) : inner ℂ (jj Φ hlam horth hrc false y) (jj Φ hlam horth hrc true y') = 0 := by
  rw [jj_apply Φ hlam horth hrc true, inner_jj, uu_ee horth, ite_eq_right (by decide), map_zero, map_zero,
    inner_zero_right]

end Glue

end FinInv.CompLat
