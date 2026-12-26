import FinInv.CompLatArray

/-!
# The construction of the array of Lemma 3.1

`exists_arr`: **Lemma 3.1** of T. S. Tomar, "Compact lattices of invariant subspaces", version 3. The notation is that
of `FinInv/CompLatArray.lean`. The map `phiL` is defined by the components `vv`; it is injective (`eq_zero_of_vv`),
and both spaces have the same dimension.

* First estimate (`exists_lower`): let `v'` be the projection of `y` onto the lower or upper spaces of `φ_α(L)`. The
  vector with the coordinates `toD v'` in the row `L` is mapped to `v'`, up to components of size `t`.
* Second estimate (`exists_upper`): `w₀ = y - v'` is orthogonal to these spaces. The vector `w` with the additional
  components `t (ofD)* w₀` at the copies `(τ, ⊤, L)` is orthogonal to the images of all vectors with coordinates in
  the columns `b ≱ L`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Q81 ISP.Base41 Classical

theorem norm_piLp_le {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] (x : PiLp 2 fun _ : ι => F) :
    ‖x‖ ≤ ∑ i, ‖x i‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _

section Blocks

variable {I : Type} [Fintype I] [DecidableEq I] {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  {S : E →L[ℂ] E} {v : I → E} {d : ℕ} (h : IsLevel S v d) {z : D →L[ℂ] D} {u : Unit → D} (hz : IsLevel z u d)
include h hz

theorem toD_pr (i : I) (x : E) : toD (z := z) (u := u) h i (h.pr i x) = toD (z := z) (u := u) h i x := by
  rw [← ofD_toD h hz, toD_ofD h hz]

theorem toD_sum (i : I) (w : I → D) : toD (z := z) (u := u) h i (∑ j, ofD (S := S) (v := v) hz j (w j)) = w i := by
  rw [← toD_pr h hz, map_sum, Finset.sum_eq_single i]
  · rw [pr_ofD h hz, ite_eq_left rfl, toD_ofD h hz]
  · intro j _ hj
    rw [pr_ofD h hz, ite_eq_right hj]
  · exact fun h1 => absurd (Finset.mem_univ i) h1

theorem sum_ofD_toD (x : E) : ∑ j, ofD (S := S) (v := v) hz j (toD (z := z) (u := u) h j x) = x := by
  simp only [ofD_toD h hz]
  exact h.sum_pr_apply x

end Blocks

section Construction

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ}
  (h : IsLevel S v d) {z : D →L[ℂ] D} {u : Unit → D} (hz : IsLevel z u d) {φ : A → P' →o P} {s : Bool}
  (hb : ∀ α, φ α ⊥ = ⊥) (ht : ∀ α, φ α ⊤ = ⊤)

/-- The map `Φ`. -/
noncomputable def phiL (t : ℝ) : PiLp 2 (fun _ : Cpy φ s => D) →ₗ[ℂ] YSp A E (Cpy₀ φ s) D where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 fun α => ∑ p, ofD (S := S) (v := v) hz p
    (vv φ s hb t (org φ s hb ht (α, p)) (WithLp.ofLp x)), WithLp.toLp 2 fun k => vv φ s hb t k.1 (WithLp.ofLp x))
  map_add' x y := by
    have h1 : ∀ k, vv φ s hb t k (WithLp.ofLp (x + y)) =
        vv φ s hb t k (WithLp.ofLp x) + vv φ s hb t k (WithLp.ofLp y) := fun k => map_add _ _ _
    simp only [h1, map_add, Finset.sum_add_distrib]
    rfl
  map_smul' c x := by
    have h1 : ∀ k, vv φ s hb t k (WithLp.ofLp (c • x)) = c • vv φ s hb t k (WithLp.ofLp x) := fun k => map_smul _ _ _
    simp only [h1, map_smul, ← Finset.smul_sum]
    rfl

theorem phiL_fst (t : ℝ) (x : PiLp 2 fun _ : Cpy φ s => D) (α : A) :
    (phiL (S := S) (v := v) hz hb ht t x).fst α =
      ∑ p, ofD (S := S) (v := v) hz p (colSum φ s (α, p) ⊥ (WithLp.ofLp x)) :=
  Finset.sum_congr rfl fun p _ => congrArg _ (vv_top_bot (k := org φ s hb ht (α, p)) hb rfl rfl _)

theorem phiL_snd (t : ℝ) (x : PiLp 2 fun _ : Cpy φ s => D) (k : Cpy₀ φ s) :
    (phiL (S := S) (v := v) hz hb ht t x).snd k = vv φ s hb t k.1 (WithLp.ofLp x) := rfl

include h in
theorem phiL_injective {t : ℝ} (ht0 : t ≠ 0) :
    Function.Injective (phiL (S := S) (v := v) (φ := φ) (s := s) hz hb ht t) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine WithLp.ofLp_injective 2 (eq_zero_of_vv hb ht0 fun k => ?_)
  by_cases hk : k.1.2.1 = ⊤ ∧ k.1.2.2 = ⊥
  · have h1 : (phiL (S := S) (v := v) hz hb ht t x).fst k.1.1.1 = 0 := by
      rw [hx]
      rfl
    rw [phiL_fst] at h1
    have h2 := toD_sum h hz k.1.1.2 fun p => colSum φ s (k.1.1.1, p) ⊥ (WithLp.ofLp x)
    rw [h1, map_zero] at h2
    rw [vv_top_bot hb hk.1 hk.2]
    exact h2.symm
  · have h1 : (phiL (S := S) (v := v) hz hb ht t x).snd ⟨k, hk⟩ = 0 := by
      rw [hx]
      rfl
    exact h1

theorem finrank_piLp (ι F : Type) [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] :
    Module.finrank ℂ (PiLp 2 fun _ : ι => F) = Fintype.card ι * Module.finrank ℂ F := by
  rw [(WithLp.linearEquiv 2 ℂ (ι → F)).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

include h hz hb ht in
theorem finrank_eq :
    Module.finrank ℂ (PiLp 2 fun _ : Cpy φ s => D) = Module.finrank ℂ (YSp A E (Cpy₀ φ s) D) := by
  rw [(WithLp.linearEquiv 2 ℂ (PiLp 2 (fun _ : A => E) × PiLp 2 fun _ : Cpy₀ φ s => D)).finrank_eq, Module.finrank_prod,
    finrank_piLp, finrank_piLp, finrank_piLp, h.finrank, hz.finrank, card_cpy hb ht, Fintype.card_prod,
    Fintype.card_unit]
  ring

theorem norm_selProj_le (a : P) (x : E) : ‖selProj h s a x‖ ≤ ‖x‖ :=
  Submodule.norm_starProjection_apply_le _ x

theorem norm_sub_selProj_le (a : P) (x : E) : ‖x - selProj h s a x‖ ≤ ‖x‖ := by
  have h1 : x - selProj h s a x = (bl h (Sel s a))ᗮ.starProjection x := by
    rw [Submodule.starProjection_orthogonal']
    rfl
  rw [h1]
  exact Submodule.norm_starProjection_apply_le _ x

theorem selProj_mem (a : P) (x : E) : selProj h s a x ∈ bl h (Sel s a) := Submodule.starProjection_apply_mem _ x

theorem inner_sub_selProj {a : P} {x g : E} (hg : g ∈ bl h (Sel s a)) : inner ℂ (x - selProj h s a x) g = 0 :=
  Submodule.inner_left_of_mem_orthogonal hg (Submodule.sub_starProjection_mem_orthogonal x)

/-- The norm of a vector whose first component is `0`. -/
theorem norm_snd_le {K₀ : Type} [Fintype K₀] {y y' : YSp A E K₀ D} (h1 : y.fst = y'.fst) {c : ℝ}
    (h2 : ∀ k, ‖y.snd k - y'.snd k‖ ≤ c) : ‖y - y'‖ ≤ Fintype.card K₀ * c := by
  have h3 : ‖y - y'‖ ^ 2 = ‖(y - y').snd‖ ^ 2 := by
    have h4 : (y - y').fst = 0 := sub_eq_zero.2 h1
    rw [WithLp.prod_norm_sq_eq_of_L2, h4, norm_zero, zero_pow two_ne_zero, zero_add]
  have h4 := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3
  rw [h4]
  refine (norm_piLp_le _).trans ((Finset.sum_le_sum fun k _ => h2 k).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The coordinates that are given by `w` in the row `L`, and `0` in all other rows. -/
noncomputable def rowVec (L : P') (w : A × Om P → D) : Cpy φ s → D := fun k => if k.1.2.1 = L then w k.1.1 else 0

theorem colSum_rowVec {L : P'} {w : A × Om P → D} (hw : ∀ τ : A × Om P, ¬ Sel s (φ τ.1 L) τ.2 → w τ = 0) (τ : A × Om P)
    {b : P'} (hτb : ¬ Sel s (φ τ.1 b) τ.2) : colSum φ s τ b (rowVec L w) = w τ := by
  rw [colSum_apply]
  by_cases hτ : Sel s (φ τ.1 L) τ.2
  · rw [Finset.sum_eq_single (⟨(τ, L, b), hτ, hτb⟩ : Cpy φ s)]
    · rw [ite_eq_left ⟨rfl, rfl⟩]
      exact ite_eq_left rfl
    · intro k _ hk
      split_ifs with h1
      · refine ite_eq_right fun h2 => hk ?_
        exact Subtype.ext (Prod.ext h1.1 (Prod.ext h2 h1.2))
      · rfl
    · exact fun h1 => absurd (Finset.mem_univ _) h1
  · rw [hw τ hτ]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h1
    · change (if k.1.2.1 = L then w k.1.1 else 0) = 0
      rw [h1.1, hw τ hτ, ite_self]
    · rfl

theorem norm_vv_rowVec_le {t : ℝ} (ht0 : 0 < t) {L : P'} {w : A × Om P → D}
    (hw : ∀ τ : A × Om P, ¬ Sel s (φ τ.1 L) τ.2 → w τ = 0) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ τ, ‖w τ‖ ≤ c) (k : Cpy₀ φ s) :
    ‖vv φ s hb t k.1 (rowVec L w)‖ ≤ t * c := by
  have h0 : 0 ≤ t * c := mul_nonneg ht0.le hc0
  by_cases hr : k.1.1.2.1 = ⊤
  · have hc' : k.1.1.2.2 ≠ ⊥ := fun hc => k.2 ⟨hr, hc⟩
    rw [vv_top hb hr hc', colSum_rowVec hw _ k.1.2.2, colSum_rowVec hw _ (b := ⊥) (by rw [hb]; exact not_sel_bot s _),
      sub_self, smul_zero, norm_zero]
    exact h0
  · by_cases hc' : k.1.1.2.2 = ⊥
    · rw [vv_bot hb hr hc', norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      refine mul_le_mul_of_nonneg_left ?_ ht0.le
      unfold rowVec
      split_ifs
      · exact hc _
      · rwa [norm_zero]
    · rw [vv_else hb hr hc']
      have h2 : rowVec (φ := φ) (s := s) L w k.1 - rowVec L w (botCol φ s hb k.1) = 0 :=
        sub_self (if k.1.1.2.1 = L then w k.1.1.1 else 0)
      rw [h2, norm_zero]
      exact h0

/-- The components of the projection of `y` onto the lower or upper spaces. -/
noncomputable def projD (u : Unit → D) (z : D →L[ℂ] D) (φ : A → P' →o P) (s : Bool) (y : PiLp 2 fun _ : A => E) (L : P')
    (τ : A × Om P) : D := toD (z := z) (u := u) h τ.2 (selProj h s (φ τ.1 L) (y τ.1))

include hz in
theorem projD_eq_zero (y : PiLp 2 fun _ : A => E) (L : P') (τ : A × Om P) (hτ : ¬ Sel s (φ τ.1 L) τ.2) :
    projD h u z φ s y L τ = 0 := by
  unfold projD
  rw [← toD_pr h hz, selProj_mem h _ _ _ hτ, map_zero]

theorem norm_projD_le (y : PiLp 2 fun _ : A => E) (L : P') (τ : A × Om P) :
    ‖projD h u z φ s y L τ‖ ≤ (∑ p, ‖toD (z := z) (u := u) h p‖) * ‖y‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ ((norm_selProj_le h _ _).trans
    (PiLp.norm_apply_le y τ.1)) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  exact Finset.single_le_sum (f := fun p => ‖toD (z := z) (u := u) h p‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ τ.2)

/-- The first estimate. -/
theorem exists_lower {t : ℝ} (ht0 : 0 < t) (y : PiLp 2 fun _ : A => E) (L : P') :
    ∃ x : PiLp 2 fun _ : Cpy φ s => D, (∀ k, ¬ k.1.2.1 ≤ L → x k = 0) ∧
      ‖phiL (S := S) (v := v) hz hb ht t x -
        WithLp.toLp 2 (WithLp.toLp 2 fun α => selProj h s (φ α L) (y α), 0)‖ ≤
        Fintype.card (Cpy₀ φ s) * (t * ((∑ p, ‖toD (z := z) (u := u) h p‖) * ‖y‖)) := by
  have hw0 := projD_eq_zero (φ := φ) (s := s) h hz y L
  have hw := norm_projD_le (φ := φ) (s := s) (z := z) (u := u) h y L
  generalize hwd : projD h u z φ s y L = w at hw0 hw
  have h0 : 0 ≤ (∑ p, ‖toD (z := z) (u := u) h p‖) * ‖y‖ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
  refine ⟨WithLp.toLp 2 (rowVec L w), fun k hk => ite_eq_right fun h1 => hk h1.le, norm_snd_le ?_ fun k => ?_⟩
  · refine WithLp.ofLp_injective 2 (funext fun α => ?_)
    refine (phiL_fst hz hb ht t _ α).trans ?_
    have h1 : ∀ p, colSum φ s (α, p) ⊥ (rowVec L w) = w (α, p) := fun p => colSum_rowVec hw0 (α, p) (by
      rw [hb]
      exact not_sel_bot s p)
    have h2 := sum_ofD_toD h hz (selProj h s (φ α L) (y α))
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h2
    exact congrArg _ ((h1 p).trans (congrFun hwd.symm (α, p)))
  · have h1 := norm_vv_rowVec_le hb ht0 hw0 h0 hw k
    have h2 : (phiL (S := S) (v := v) hz hb ht t (WithLp.toLp 2 (rowVec L w))).snd k - (0 : D) =
        vv φ s hb t k.1 (rowVec L w) := sub_zero _
    exact (congrArg norm h2).le.trans h1

include ht in
/-- A sum over the copies `(τ, ⊤, L)`. -/
theorem sum_topRow {L : P'} (hL : L ≠ ⊥) {c : A × Om P → ℂ} (hc : ∀ τ : A × Om P, Sel s (φ τ.1 L) τ.2 → c τ = 0) :
    ∑ k : Cpy₀ φ s, (if k.1.1.2.1 = ⊤ ∧ k.1.1.2.2 = L then c k.1.1.1 else 0) = ∑ τ, c τ := by
  have e1 : ∀ k : Cpy₀ φ s, (if k.1.1.2.1 = ⊤ ∧ k.1.1.2.2 = L then c k.1.1.1 else 0) =
      ∑ τ, if (k.1.1.2.1 = ⊤ ∧ k.1.1.2.2 = L) ∧ k.1.1.1 = τ then c τ else 0 := fun k => by
    by_cases h1 : k.1.1.2.1 = ⊤ ∧ k.1.1.2.2 = L
    · rw [ite_eq_left h1, Finset.sum_eq_single k.1.1.1]
      · rw [ite_eq_left ⟨h1, rfl⟩]
      · exact fun τ _ hτ => ite_eq_right fun h2 => hτ h2.2.symm
      · exact fun h2 => absurd (Finset.mem_univ _) h2
    · rw [ite_eq_right h1]
      exact (Finset.sum_eq_zero fun τ _ => ite_eq_right fun h2 => h1 h2.1).symm
  rw [Finset.sum_congr rfl fun k _ => e1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hτ : Sel s (φ τ.1 L) τ.2
  · rw [hc τ hτ]
    exact Finset.sum_eq_zero fun k _ => ite_self _
  · let k₀ : Cpy₀ φ s := ⟨⟨(τ, ⊤, L), by rw [ht]; exact sel_top s _, hτ⟩, fun h1 => hL h1.2⟩
    rw [Finset.sum_eq_single k₀]
    · exact ite_eq_left ⟨⟨rfl, rfl⟩, rfl⟩
    · intro k _ hk
      refine ite_eq_right fun h1 => hk ?_
      exact Subtype.ext (Subtype.ext (Prod.ext h1.2 (Prod.ext h1.1.1 h1.1.2)))
    · exact fun h1 => absurd (Finset.mem_univ _) h1

theorem inner_topRow {t : ℝ} (ht0 : 0 < t) {L : P'} (hL : L ≠ ⊥) (a : A × Om P → D) {x : Cpy φ s → D}
    (hx : ∀ τ, colSum φ s τ L x = 0) (k : Cpy₀ φ s) :
    inner ℂ (if k.1.1.2.1 = ⊤ ∧ k.1.1.2.2 = L then (t : ℂ) • a k.1.1.1 else 0) (vv φ s hb t k.1 x) =
      -if k.1.1.2.1 = ⊤ ∧ k.1.1.2.2 = L then inner ℂ (a k.1.1.1) (colSum φ s k.1.1.1 ⊥ x) else (0 : ℂ) := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
  by_cases h1 : k.1.1.2.1 = ⊤ ∧ k.1.1.2.2 = L
  · have h2 : k.1.1.2.2 ≠ ⊥ := fun h => hL (h1.2.symm.trans h)
    rw [ite_eq_left h1, ite_eq_left h1, vv_top hb h1.1 h2, h1.2, hx, zero_sub, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, ← mul_assoc, mul_inv_cancel₀ htc, one_mul, inner_neg_right]
  · rw [ite_eq_right h1, ite_eq_right h1, inner_zero_left, neg_zero]

/-- The second estimate. -/
theorem exists_upper {t : ℝ} (ht0 : 0 < t) (y : PiLp 2 fun _ : A => E) (L : P') : ∃ w : YSp A E (Cpy₀ φ s) D,
    (∀ x : PiLp 2 fun _ : Cpy φ s => D, (∀ k, L ≤ k.1.2.2 → x k = 0) →
      inner ℂ w (phiL (S := S) (v := v) hz hb ht t x) = 0) ∧
    ‖w - WithLp.toLp 2 (WithLp.toLp 2 fun α => y α - selProj h s (φ α L) (y α), 0)‖ ≤
      Fintype.card (Cpy₀ φ s) * (t * ((∑ p, ‖ofD (S := S) (v := v) hz p‖) * ‖y‖)) := by
  have _ : CompleteSpace E := FiniteDimensional.complete ℂ E
  have _ : CompleteSpace D := FiniteDimensional.complete ℂ D
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : A → E, w₀ = fun α => y α - selProj h s (φ α L) (y α) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : A × Om P → D,
    a = fun τ => ContinuousLinearMap.adjoint (ofD (S := S) (v := v) hz τ.2) (w₀ τ.1) := ⟨_, rfl⟩
  have ha1 : ∀ τ x, inner ℂ (a τ) x = inner ℂ (w₀ τ.1) (ofD (S := S) (v := v) hz τ.2 x) := fun τ x => by
    rw [ha]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have ha0 : ∀ τ : A × Om P, Sel s (φ τ.1 L) τ.2 → ∀ x, inner ℂ (a τ) x = 0 := fun τ hτ x => by
    rw [ha1, hw₀]
    exact inner_sub_selProj h (bl_block hτ (by rw [pr_ofD h hz, ite_eq_left rfl]))
  have h0 : 0 ≤ (∑ p, ‖ofD (S := S) (v := v) hz p‖) * ‖y‖ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
  have ha2 : ∀ τ, ‖a τ‖ ≤ (∑ p, ‖ofD (S := S) (v := v) hz p‖) * ‖y‖ := fun τ => by
    rw [ha, hw₀]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ ((norm_sub_selProj_le h _ _).trans
      (PiLp.norm_apply_le y _)) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    rw [LinearIsometryEquiv.norm_map]
    exact Finset.single_le_sum (f := fun p => ‖ofD (S := S) (v := v) hz p‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ _)
  refine ⟨WithLp.toLp 2 (WithLp.toLp 2 w₀,
    WithLp.toLp 2 fun k => if k.1.1.2.1 = ⊤ ∧ k.1.1.2.2 = L then (t : ℂ) • a k.1.1.1 else 0), fun x hx => ?_,
    norm_snd_le (congrArg (WithLp.toLp 2) hw₀) fun k => ?_⟩
  · by_cases hL : L = ⊥
    · have h1 : x = 0 := WithLp.ofLp_injective 2 (funext fun k => hx k (hL ▸ bot_le))
      rw [h1, map_zero, inner_zero_right]
    have hcL : ∀ τ, colSum φ s τ L (WithLp.ofLp x) = 0 := fun τ => by
      rw [colSum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with h1
      · exact hx k h1.2.ge
      · rfl
    obtain ⟨c, hc⟩ : ∃ c : A × Om P → ℂ, c = fun τ => inner ℂ (a τ) (colSum φ s τ ⊥ (WithLp.ofLp x)) := ⟨_, rfl⟩
    have e1 : inner ℂ (WithLp.toLp 2 w₀ : PiLp 2 fun _ : A => E) (phiL (S := S) (v := v) hz hb ht t x).fst =
        ∑ τ, c τ := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [phiL_fst, inner_sum, hc]
      exact Finset.sum_congr rfl fun p _ => (ha1 (α, p) _).symm
    have e2 : inner ℂ (WithLp.toLp 2 fun k => if k.1.1.2.1 = ⊤ ∧ k.1.1.2.2 = L then (t : ℂ) • a k.1.1.1 else 0 :
        PiLp 2 fun _ : Cpy₀ φ s => D) (phiL (S := S) (v := v) hz hb ht t x).snd = -∑ τ, c τ := by
      rw [PiLp.inner_apply, ← sum_topRow (φ := φ) (s := s) ht hL (c := c) (fun τ hτ => by rw [hc]; exact ha0 τ hτ _),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hc]
      exact inner_topRow hb ht0 hL a hcL k
    rw [WithLp.prod_inner_apply]
    refine (congrArg₂ (· + ·) e1 e2).trans ?_
    exact add_neg_cancel _
  · change ‖(if k.1.1.2.1 = ⊤ ∧ k.1.1.2.2 = L then (t : ℂ) • a k.1.1.1 else 0) - 0‖ ≤ _
    rw [sub_zero]
    split_ifs
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact mul_le_mul_of_nonneg_left (ha2 _) ht0.le
    · rw [norm_zero]
      exact mul_nonneg ht0.le h0

include hz hb ht in
/-- **Lemma 3.1.** -/
theorem exists_arr {ϱ : ℝ} (hϱ : 0 < ϱ) : Nonempty (Arr h z φ s ϱ) := by
  set c₁ := ∑ p, ‖toD (z := z) (u := u) h p‖ with hc₁
  set c₂ := ∑ p, ‖ofD (S := S) (v := v) hz p‖ with hc₂
  have h1 : 0 ≤ c₁ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : 0 ≤ c₂ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set n : ℝ := (Fintype.card (Cpy₀ φ s) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set t : ℝ := ϱ / (n * (c₁ + c₂) + 1) with htd
  have h3 : 0 < n * (c₁ + c₂) + 1 := by positivity
  have ht0 : 0 < t := by positivity
  have h4 : t * (n * (c₁ + c₂) + 1) = ϱ := div_mul_cancel₀ _ h3.ne'
  have hbd : ∀ c, 0 ≤ c → c ≤ c₁ + c₂ → ∀ r : ℝ, 0 ≤ r → n * (t * (c * r)) ≤ ϱ * r := fun c hc hc' r hr => by
    have h5 : n * c ≤ n * (c₁ + c₂) + 1 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 ht0.le
    rw [h4] at h6
    calc n * (t * (c * r)) = t * (n * c) * r := by ring
      _ ≤ ϱ * r := mul_le_mul_of_nonneg_right h6 hr
  let Φ : PiLp 2 (fun _ : Cpy φ s => D) ≃ₗ[ℂ] YSp A E (Cpy₀ φ s) D := LinearMap.linearEquivOfInjective
    (phiL (S := S) (v := v) hz hb ht t) (phiL_injective h hz hb ht ht0.ne') (finrank_eq h hz hb ht)
  have hΦ : ∀ x, Φ x = phiL (S := S) (v := v) hz hb ht t x := fun x => rfl
  refine ⟨{ K := Cpy φ s, ty := fun k => k.1.1, row := fun k => k.1.2.1, col := fun k => k.1.2.2,
            not_le := fun k h5 => k.2.2 (k.2.1.mono ((φ k.1.1.1).monotone h5)),
            K₀ := Cpy₀ φ s, ty₀ := fun k => k.1.1.1, Φ := Φ.toContinuousLinearEquiv,
            act_fst := fun g x α => ?_, act_snd := fun g x k => ?_, lower := fun y L => ?_, upper := fun y L => ?_ }⟩
  · change (phiL (S := S) (v := v) hz hb ht t _).fst α = ∑ p, aeval S (g (α, p)) (h.pr p
      ((phiL (S := S) (v := v) hz hb ht t x).fst α))
    rw [phiL_fst, phiL_fst]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h5 := vv_act (t := t) hb (fun τ => aeval z (g τ)) (WithLp.ofLp x) (org φ s hb ht (α, p))
    rw [vv_top_bot hb rfl rfl, vv_top_bot hb rfl rfl] at h5
    rw [map_sum, Finset.sum_eq_single p]
    · rw [pr_ofD h hz, ite_eq_left rfl, ← ofD_aeval h hz]
      exact congrArg _ h5
    · intro q _ hq
      rw [pr_ofD h hz, ite_eq_right hq]
    · exact fun h6 => absurd (Finset.mem_univ p) h6
  · exact vv_act (t := t) hb (fun τ => aeval z (g τ)) (WithLp.ofLp x) k.1
  · obtain ⟨x, h5, h6⟩ := exists_lower (φ := φ) (s := s) h hz hb ht ht0 y L
    exact ⟨x, h5, h6.trans (hbd c₁ h1 (by linarith) _ (norm_nonneg _))⟩
  · obtain ⟨w, h5, h6⟩ := exists_upper (φ := φ) (s := s) h hz hb ht ht0 y L
    exact ⟨w, h5, h6.trans (hbd c₂ h2 (by linarith) _ (norm_nonneg _))⟩

end Construction

end FinInv.CompLat
