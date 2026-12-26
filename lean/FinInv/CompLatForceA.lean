import FinInv.CompLatLiftFour
import FinInv.CompLatLimit
import FinInv.SpecCompLatForce

/-!
# Four submodules

The notation is that of `FinInv/CompLatLiftFour.lean`. This is Lemma 3.3 of T. S. Tomar, "Compact lattices of invariant
subspaces", version 3, in the form that is used here: the fourth map is `x ↦ x + Ψ z x`, without the numbers `λ` of the
paper, and the conclusion is about an operator on `E` that commutes with `S`.

* `ib x`: the vector of `E^A ⊆ Y` with the components `|A|^{-1/2} x`. `mw B`: the compression of an operator `B` on
  `Y` to these vectors; `inner_ib`.
* `mw_comm`: let `B` map the ranges of the four maps `jj4` into themselves. Then `B` maps `E^A` into itself and commutes
  there with the sum of the copies of `S`, and `mw B` commutes with `S`. For the maps `x ↦ x` and `x ↦ Ψ x` this gives
  `B = A ⊕ A'` on the sum of `E^A` and the free copies, for `x ↦ x + Ψ x` it gives `A' Ψ = Ψ A`, and for `x ↦ x + Ψ z x`
  it gives `A z = z A`.
* `exists_mw`: **Lemma 3.3**. For `ε > 0` there is `δ > 0` such that `mw B` has distance at most `ε` from an operator
  that commutes with `S`, if `‖B‖ ≤ 1` and `B` maps the four ranges into themselves up to the error `δ`. The proof is
  by compactness.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 ISP.Base41 Classical Filter Topology

section Four

variable {P A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Fintype A] [Nonempty A] {E D K₀ : Type} [Fintype K₀]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [FiniteDimensional ℂ D] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ}

/-- The vector of `E^A` with the components `|A|^{-1/2} x`. -/
noncomputable def ib (A K₀ D : Type) [Fintype A] [Fintype K₀] [NormedAddCommGroup D] (x : E) : YSp A E K₀ D :=
  WithLp.toLp 2 (cp fun _ => x, 0)

theorem norm_ib (x : E) : ‖ib A K₀ D x‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖(cp fun _ : A => x)‖ ^ 2 + ‖(0 : PiLp 2 fun _ : K₀ => D)‖ ^ 2 = _
  rw [norm_cp, norm_zero, zero_pow two_ne_zero, add_zero]

/-- The factor `|A|^{-1/2}`. -/
noncomputable def sA (A : Type) [Fintype A] : ℂ := ((√(Fintype.card A) : ℝ) : ℂ)⁻¹

/-- The adjoint of `ib`. -/
noncomputable def ibs (w : YSp A E K₀ D) : E := sA A • ∑ α, w.fst α

theorem inner_ib (y : E) (w : YSp A E K₀ D) : inner ℂ (ib A K₀ D y) w = inner ℂ y (ibs w) := by
  have h1 : inner ℂ (ib A K₀ D y) w = inner ℂ (cp fun _ : A => y) w.fst + inner ℂ (0 : PiLp 2 fun _ : K₀ => D) w.snd :=
    rfl
  rw [h1, inner_zero_left, add_zero, PiLp.inner_apply, ibs, inner_smul_right, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  change inner ℂ ((((√(Fintype.card A) : ℝ) : ℂ)⁻¹) • y) _ = _
  rw [inner_smul_left, map_inv₀, Complex.conj_ofReal]
  rfl

/-- The compression of `B` to `E`. -/
noncomputable def mw (B : YSp A E K₀ D →L[ℂ] YSp A E K₀ D) : E →L[ℂ] E := LinearMap.toContinuousLinearMap
  { toFun := fun x => ibs (B (ib A K₀ D x))
    map_add' := fun x y => ext_inner_left ℂ fun w => by
      have h1 : ib A K₀ D (x + y) = ib A K₀ D x + ib A K₀ D y :=
        congrArg (WithLp.toLp 2) (Prod.ext (piLp_ext fun _ => smul_add _ x y) (add_zero _).symm)
      rw [inner_add_right, ← inner_ib, ← inner_ib, ← inner_ib, h1, map_add, inner_add_right]
    map_smul' := fun c x => ext_inner_left ℂ fun w => by
      have h1 : ib A K₀ D (c • x) = c • ib A K₀ D x :=
        congrArg (WithLp.toLp 2) (Prod.ext (piLp_ext fun _ => smul_comm _ c x) (smul_zero _).symm)
      rw [RingHom.id_apply, inner_smul_right, ← inner_ib, ← inner_ib, h1, map_smul, inner_smul_right] }

theorem inner_mw (B : YSp A E K₀ D →L[ℂ] YSp A E K₀ D) (x y : E) :
    inner ℂ y (mw B x) = inner ℂ (ib A K₀ D y) (B (ib A K₀ D x)) := (inner_ib y _).symm

/-- The copies of `S` on `E^A`. -/
theorem ibs_S (S : E →L[ℂ] E) (w : YSp A E K₀ D) (w' : YSp A E K₀ D) (h : ∀ α, w'.fst α = S (w.fst α)) :
    ibs w' = S (ibs w) := by
  rw [ibs, ibs, map_smul, map_sum]
  exact congrArg (sA A • ·) (Finset.sum_congr rfl fun α _ => h α)

variable (h : IsLevel S v d) {z : D →L[ℂ] D} {u : Unit → D} (hz : IsLevel z u d)

theorem jV_fst (x : A × Om P → D) (α : A) :
    (jV S v hz A K₀ x).fst α = ∑ p, ofD (S := S) (v := v) hz p (x (α, p)) := rfl

include h in
theorem jV_inj {x x' : A × Om P → D} (hx : ∀ α, (jV S v hz A K₀ x).fst α = (jV S v hz A K₀ x').fst α) : x = x' := by
  refine funext fun ⟨α, p⟩ => ?_
  have h1 := hx α
  rw [jV_fst, jV_fst] at h1
  have h2 := congrArg (toD (z := z) (u := u) h p) h1
  rwa [toD_sum h hz p fun p => x (α, p), toD_sum h hz p fun p => x' (α, p)] at h2

include h in
/-- Every vector of `E^A` is in the range of `jV`. -/
theorem exists_jV (y : PiLp 2 fun _ : A => E) : ∃ x, jV S v hz A K₀ x = WithLp.toLp 2 (y, 0) :=
  ⟨fun q => toD (z := z) (u := u) h q.2 (y q.1),
    congrArg (WithLp.toLp 2) (Prod.ext (piLp_ext fun α => sum_ofD_toD h hz (y α)) rfl)⟩

/-- The components of `jV y₁ + jF y₂`. -/
theorem jV_add_jF_fst (y₁ y₂ : A × Om P → D) (α : A) :
    (jV S v hz A (K₀ ⊕ (A × Om P)) y₁ + jF A E K₀ D _ y₂).fst α = (jV S v hz A (K₀ ⊕ (A × Om P)) y₁).fst α :=
  add_zero _

theorem jV_add_jF_snd (y₁ y₂ : A × Om P → D) (m : A × Om P) :
    (jV S v hz A (K₀ ⊕ (A × Om P)) y₁ + jF A E K₀ D _ y₂).snd (.inr m) = y₂ m := zero_add _

include h in
theorem jV_jF_inj {y₁ y₂ y₁' y₂' : A × Om P → D}
    (he : jV S v hz A (K₀ ⊕ (A × Om P)) y₁ + jF A E K₀ D _ y₂ =
      jV S v hz A (K₀ ⊕ (A × Om P)) y₁' + jF A E K₀ D _ y₂') : y₁ = y₁' ∧ y₂ = y₂' := by
  constructor
  · refine jV_inj (K₀ := K₀ ⊕ (A × Om P)) h hz fun α => ?_
    rw [← jV_add_jF_fst (K₀ := K₀) hz y₁ y₂, ← jV_add_jF_fst (K₀ := K₀) hz y₁' y₂', he]
  · refine funext fun m => ?_
    rw [← jV_add_jF_snd (K₀ := K₀) (S := S) (v := v) hz y₁ y₂ m,
      ← jV_add_jF_snd (K₀ := K₀) (S := S) (v := v) hz y₁' y₂' m, he]

include h in
/-- **The exact statement.** -/
theorem mw_comm {B : YSp A E (K₀ ⊕ (A × Om P)) D →L[ℂ] YSp A E (K₀ ⊕ (A × Om P)) D}
    (hB : ∀ l < 4, ∀ x, ∃ x', B (jj4 S v hz A K₀ l x) = jj4 S v hz A K₀ l x') : mw B * S = S * mw B := by
  choose a ha using hB 0 (by omega)
  choose a' ha' using hB 1 (by omega)
  choose b hb using hB 2 (by omega)
  choose c hc using hB 3 (by omega)
  have e0 : ∀ x, B (jV S v hz A _ x) = jV S v hz A _ (a x) := ha
  have e1 : ∀ x, B (jF A E K₀ D _ x) = jF A E K₀ D _ (a' x) := ha'
  have e2 : ∀ x, B (jV S v hz A _ x + jF A E K₀ D _ x) = jV S v hz A _ (b x) + jF A E K₀ D _ (b x) := hb
  have e3 : ∀ x, B (jV S v hz A _ x + jF A E K₀ D _ (zM z _ x)) =
      jV S v hz A _ (c x) + jF A E K₀ D _ (zM z _ (c x)) := hc
  have h1 : ∀ x, a' x = a x := fun x => by
    have h2 := e2 x
    rw [map_add, e0, e1] at h2
    obtain ⟨h3, h4⟩ := jV_jF_inj h hz h2
    rw [h4, ← h3]
  have h2 : ∀ x, a (zM z _ x) = zM z _ (a x) := fun x => by
    have h3 := e3 x
    rw [map_add, e0, e1, h1] at h3
    obtain ⟨h4, h5⟩ := jV_jF_inj h hz h3
    rw [h5, ← h4]
  -- the operator `S` on `E^A`
  have hS : ∀ x : A × Om P → D, ∀ α, (jV S v hz A (K₀ ⊕ (A × Om P)) (zM z _ x)).fst α =
      S ((jV S v hz A (K₀ ⊕ (A × Om P)) x).fst α) := fun x α => by
    rw [jV_fst, jV_fst, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h3 := ofD_aeval h hz p X (x (α, p))
    rwa [aeval_X, aeval_X] at h3
  refine ContinuousLinearMap.ext fun x => ?_
  change ibs (B (ib A _ D (S x))) = S (ibs (B (ib A _ D x)))
  obtain ⟨y, hy⟩ := exists_jV (K₀ := K₀ ⊕ (A × Om P)) h hz (cp fun _ : A => x)
  have h3 : ib A (K₀ ⊕ (A × Om P)) D (S x) = jV S v hz A _ (zM z _ y) := by
    refine congrArg (WithLp.toLp 2) (Prod.ext (piLp_ext fun α => ?_) rfl)
    have h4 := hS y α
    rw [hy] at h4
    refine Eq.trans ?_ h4.symm
    exact (map_smul S _ x).symm
  have h4 : ib A (K₀ ⊕ (A × Om P)) D x = jV S v hz A _ y := hy.symm
  rw [h3, h4, e0, e0, h2]
  exact ibs_S S _ _ (hS (a y))

include h in
/-- **Lemma 3.3.** -/
theorem exists_mw (K₀ : Type) [Fintype K₀] {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ∀ B : YSp A E (K₀ ⊕ (A × Om P)) D →L[ℂ] YSp A E (K₀ ⊕ (A × Om P)) D, ‖B‖ ≤ 1 →
      (∀ l < 4, ∀ x, ∃ x', ‖B (jj4 S v hz A K₀ l x) - jj4 S v hz A K₀ l x'‖ ≤ δ * ‖x‖) →
      ∃ W : E →L[ℂ] E, W * S = S * W ∧ ∀ x y : E,
        ‖inner ℂ (ib A _ D y) (B (ib A _ D x)) - inner ℂ y (W x)‖ ≤ ε * ‖x‖ * ‖y‖ := by
  by_contra hcon
  push Not at hcon
  choose B hB hB4 hW using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  have _ : ProperSpace (YSp A E (K₀ ⊕ (A × Om P)) D →L[ℂ] YSp A E (K₀ ⊕ (A × Om P)) D) :=
    FiniteDimensional.proper ℂ _
  obtain ⟨B₁, -, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : YSp A E (K₀ ⊕ (A × Om P)) D →L[ℂ] _) 1).tendsto_subseq
    (x := B) fun k => mem_closedBall_zero_iff.2 (hB k)
  have h0 : Tendsto (fun k => 1 / ((ψ k : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop
  have hev : ∀ y, Tendsto (fun k => B (ψ k) y) atTop (𝓝 (B₁ y)) := fun y =>
    ((ContinuousLinearMap.apply ℂ _ y).continuous.tendsto B₁).comp hlim
  have h1 : ∀ l < 4, ∀ x, ∃ x', B₁ (jj4 S v hz A K₀ l x) = jj4 S v hz A K₀ l x' := fun l hl x => by
    choose x' hx' using fun k => hB4 (ψ k) l hl x
    have h2 : Tendsto (fun k => jj4 S v hz A K₀ l (x' k)) atTop (𝓝 (B₁ (jj4 S v hz A K₀ l x))) := by
      have h3 : Tendsto (fun k => B (ψ k) (jj4 S v hz A K₀ l x) - jj4 S v hz A K₀ l (x' k)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k => hx' k) ?_
        have h4 := h0.mul_const ‖x‖
        rwa [zero_mul] at h4
      have h4 := (hev (jj4 S v hz A K₀ l x)).sub h3
      rw [sub_zero] at h4
      exact h4.congr fun k => sub_sub_cancel _ _
    have h3 : IsClosed ((LinearMap.range (jj4 S v hz A K₀ l) : Submodule ℂ (YSp A E (K₀ ⊕ (A × Om P)) D)) :
        Set (YSp A E (K₀ ⊕ (A × Om P)) D)) := Submodule.closed_of_finiteDimensional _
    obtain ⟨x'', hx''⟩ := h3.mem_of_tendsto h2 (Eventually.of_forall fun k => ⟨x' k, rfl⟩)
    exact ⟨x'', hx''.symm⟩
  obtain ⟨k, hk⟩ := ((tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually_le_const hε).exists
  obtain ⟨x, y, hxy⟩ := hW (ψ k) (mw B₁) (mw_comm h hz h1)
  refine not_le_of_gt hxy ?_
  rw [inner_mw, ← inner_sub_right, ← _root_.sub_apply]
  refine (norm_inner_le_norm _ _).trans ?_
  have h2 := ((B ∘ ψ) k - B₁).le_of_opNorm_le hk (ib A _ D x)
  rw [norm_ib] at h2 ⊢
  refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg y)).trans (le_of_eq ?_)
  ring

end Four

end FinInv.CompLat
