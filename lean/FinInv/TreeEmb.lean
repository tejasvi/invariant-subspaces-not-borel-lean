import FinInv.CompLatLimit
import Mathlib.Data.Nat.Pairing

/-!
# Copies of a finite-dimensional space that fill a part of `ℓ²`

This belongs to T. S. Tomar, "Operators with invariant subspaces do not form a Borel set", Section 8 (the dependence on
the tree). There the limit space of the construction is identified with `ℓ²` by means of spaces of square integrable
functions of paths. Here the identification is made step by step, with finite sums only.

Let `b_{q,i}` (`bb q i`), `q, i ∈ ℕ`, be an orthonormal basis of `ℓ²`. The vectors with the same `q` form a *row*.

* `EmbD E`: infinitely many isometries `ω_j : E → ℓ²`, `j ∈ ℕ`, with pairwise orthogonal ranges, and a number `p` such
  that the ranges together span the first `p` rows.
* `exists_unit`: an orthonormal basis `c_0, …, c_{N-1}` of `ℂ^K`, `N = |K|`, such that `c_0` is constant.
* `exists_emb_step`: let `V` be an isometry of the orthogonal sum of copies of `E`, with the index set `K`, into `E'`,
  and let the orthonormal family `r` span the orthogonal complement of its range. For given `ω` and `p` there are data
  `ω'` and `p'` for `E'` with `ω_{Nj+i}(x) = ω'_j(V(c_i(κ) x)_κ)`. If `r` is not empty, then `p' = p + 1`, and every
  vector of the row `p` is of the form `ω'_j(r_l)`. The definition is
  `ω'_j(x) = ∑_i ω_{Nj+i}(u_i(V*x)) + ∑_l ⟨r_l, x⟩ b_{p,l+|r|j}`, where `u_i(y) = ∑_κ conj(c_i(κ)) y_κ`.
* `exists_emb_start`: data with `p = 1` for a space `E ≠ 0`.

The formula for `ω` in terms of `ω'` is the relation of the Haar functions for a division into `N` parts, in terms of
the coefficients.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Tree

open ISP ISP.Base41 FinInv.Base0 FinInv.CompLat Classical

/-- The standard basis of `ℓ²`, with the index `(q, i)`. -/
noncomputable def bb (q i : ℕ) : ell2 :=
  (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ell2) : HilbertBasis ℕ ℂ ell2) (Nat.pair q i)

theorem inner_bb (q i q' i' : ℕ) : inner ℂ (bb q i) (bb q' i') = if q = q' ∧ i = i' then (1 : ℂ) else 0 := by
  unfold bb
  rw [orthonormal_iff_ite.1 (HilbertBasis.orthonormal _)]
  exact if_congr Nat.pair_eq_pair rfl rfl

theorem eq_zero_of_bb {h : ell2} (H : ∀ q i, inner ℂ (bb q i) h = 0) : h = 0 := by
  obtain ⟨b, hb⟩ : ∃ b : HilbertBasis ℕ ℂ ell2, b = HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ell2) := ⟨_, rfl⟩
  refine b.repr.map_eq_zero_iff.1 (lp.ext (funext fun n => ?_))
  rw [b.repr_apply_apply]
  have h1 := H (Nat.unpair n).1 (Nat.unpair n).2
  unfold bb at h1
  rw [Nat.pair_unpair] at h1
  rw [hb]
  exact h1

/-- Isometries of `E` into `ℓ²` whose ranges span the first rows. -/
structure EmbD (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  /-- The isometries. -/
  ω : ℕ → E →ₗ[ℂ] ell2
  /-- The number of the rows. -/
  p : ℕ
  inner_ω : ∀ i j x y, inner ℂ (ω i x) (ω j y) = if i = j then (inner ℂ x y : ℂ) else 0
  row : ∀ j x q i, p ≤ q → inner ℂ (ω j x) (bb q i) = (0 : ℂ)
  full : ∀ h : ell2, (∀ j x, inner ℂ (ω j x) h = (0 : ℂ)) → (∀ q i, p ≤ q → inner ℂ (bb q i) h = (0 : ℂ)) → h = 0

section Units

variable {K : Type} [Fintype K] [Nonempty K]

/-- An orthonormal basis that contains the constant unit vector. -/
theorem exists_unit : ∃ (N : ℕ) (hN : 0 < N) (c : Fin N → K → ℂ), N = Fintype.card K ∧
    (∀ κ, c ⟨0, hN⟩ κ = ((√(Fintype.card K) : ℝ) : ℂ)⁻¹) ∧
    (∀ i i', ∑ κ, (starRingEnd ℂ) (c i κ) * c i' κ = if i = i' then 1 else 0) ∧
    ∀ κ κ', ∑ i, (starRingEnd ℂ) (c i κ) * c i κ' = if κ = κ' then 1 else 0 := by
  have hN : 0 < Fintype.card K := Fintype.card_pos
  have hNr : (0 : ℝ) < Fintype.card K := by exact_mod_cast hN
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = ((√(Fintype.card K) : ℝ) : ℂ)⁻¹ := ⟨_, rfl⟩
  have hin : ∀ u v : EuclideanSpace ℂ K, inner ℂ u v = ∑ κ, (starRingEnd ℂ) (u κ) * v κ := fun u v => by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun κ _ => (RCLike.inner_apply' _ _)
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℂ K, v = WithLp.toLp 2 fun _ => a := ⟨_, rfl⟩
  have hvv : inner ℂ v v = (1 : ℂ) := by
    have h1 : (starRingEnd ℂ) a * a = ((Fintype.card K : ℝ) : ℂ)⁻¹ := by
      rw [ha, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hNr.le]
    rw [hin, hv]
    change ∑ _κ : K, (starRingEnd ℂ) a * a = 1
    rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.ofReal_natCast]
    exact mul_inv_cancel₀ (by exact_mod_cast hN.ne')
  have hvn : ‖v‖ = 1 := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
    rw [hvv] at h1
    have h2 : ‖v‖ ^ 2 = 1 := Complex.ofReal_injective (by
      rw [Complex.ofReal_pow, Complex.ofReal_one]
      exact h1.symm)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ) (E := EuclideanSpace ℂ K)
    (ι := Fin (Fintype.card K)) (by rw [finrank_euclideanSpace, Fintype.card_fin]) (v := fun _ => v)
    (s := {⟨0, hN⟩}) ⟨fun _ => hvn, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  refine ⟨Fintype.card K, hN, fun i κ => b i κ, rfl, fun κ => ?_, fun i i' => ?_, fun κ κ' => ?_⟩
  · change b ⟨0, hN⟩ κ = _
    rw [hb _ (Set.mem_singleton _), hv, ← ha]
  · rw [← hin]
    exact orthonormal_iff_ite.1 b.orthonormal i i'
  · have h1 := b.sum_inner_mul_inner (EuclideanSpace.single κ' (1 : ℂ)) (EuclideanSpace.single κ (1 : ℂ))
    rw [orthonormal_iff_ite.1 (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := K)) κ' κ] at h1
    rw [show (if κ = κ' then (1 : ℂ) else 0) = if κ' = κ then 1 else 0 from if_congr eq_comm rfl rfl, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one, one_mul, one_mul, mul_comm]

end Units

section Step

variable {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup E']
  [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'] {K κ : Type} [Fintype K] [Fintype κ]

/-- The relation between the data for `E` and for `E'`. -/
structure EStep (V : (PiLp 2 fun _ : K => E) →ₗᵢ[ℂ] E') (r : κ → E') (d : EmbD E) (d' : EmbD E') : Prop where
  copies : ∃ (N : ℕ) (hN : 0 < N) (c : Fin N → K → ℂ), N = Fintype.card K ∧
    (∀ k, c ⟨0, hN⟩ k = ((√(Fintype.card K) : ℝ) : ℂ)⁻¹) ∧
    ∀ j (i : Fin N) x, d.ω (N * j + i) x = d'.ω j (V (WithLp.toLp 2 fun k => c i k • x))
  rows : Nonempty κ → d'.p = d.p + 1 ∧ ∀ i, ∃ j l, bb d.p i = d'.ω j (r l)
  rows' : IsEmpty κ → d'.p = d.p

/-- The combination of the components of `y`. -/
noncomputable def uu (c : K → ℂ) : (PiLp 2 fun _ : K => E) →ₗ[ℂ] E where
  toFun y := ∑ k, (starRingEnd ℂ) (c k) • y k
  map_add' y y' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => smul_add _ _ _
  map_smul' a y := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

theorem uu_apply' (c : K → ℂ) (y : PiLp 2 fun _ : K => E) : uu c y = ∑ k, (starRingEnd ℂ) (c k) • y k := rfl

theorem sum_inner_uu {N : ℕ} {c : Fin N → K → ℂ}
    (hc : ∀ k k', ∑ i, (starRingEnd ℂ) (c i k) * c i k' = if k = k' then 1 else 0) (y y' : PiLp 2 fun _ : K => E) :
    ∑ i, inner ℂ (uu (c i) y) (uu (c i) y') = (inner ℂ y y' : ℂ) := by
  have h1 : ∀ i, (inner ℂ (uu (c i) y) (uu (c i) y') : ℂ) =
      ∑ k, ∑ k', (starRingEnd ℂ) (c i k') * c i k * inner ℂ (y k) (y' k') := fun i => by
    rw [uu_apply', uu_apply', sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [inner_smul_left, inner_smul_right, Complex.conj_conj]
    ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hc, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k)]

/-- Numbers in the division with remainder. -/
theorem add_mul_inj {N j j' : ℕ} {i i' : Fin N} (h : N * j + i = N * j' + i') : j = j' ∧ i = i' := by
  have h1 : ∀ (j : ℕ) (i : Fin N), (N * j + i) / N = j ∧ (N * j + i) % N = i := fun j i => by
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) i.2
    exact ⟨by rw [Nat.mul_add_div hN, Nat.div_eq_of_lt i.2, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]⟩
  exact ⟨by rw [← (h1 j i).1, h, (h1 j' i').1], Fin.ext (by rw [← (h1 j i).2, h, (h1 j' i').2])⟩

/-- The coefficients of the rows. -/
noncomputable def rr' (r : κ → E') (q : ℕ) (e : κ ≃ Fin (Fintype.card κ)) (j : ℕ) : E' →ₗ[ℂ] ell2 where
  toFun x := ∑ l, (inner ℂ (r l) x : ℂ) • bb q (Fintype.card κ * j + e l)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [inner_add_right, add_smul]
  map_smul' a x := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [inner_smul_right, mul_smul]

theorem rr'_apply (r : κ → E') (q : ℕ) (e : κ ≃ Fin (Fintype.card κ)) (j : ℕ) (x : E') :
    rr' r q e j x = ∑ l, (inner ℂ (r l) x : ℂ) • bb q (Fintype.card κ * j + e l) := rfl

theorem inner_rr' (r : κ → E') (q : ℕ) (e : κ ≃ Fin (Fintype.card κ)) (i j : ℕ) (x y : E') :
    inner ℂ (rr' r q e i x) (rr' r q e j y) = if i = j then ∑ l, inner ℂ x (r l) * (inner ℂ (r l) y : ℂ) else 0 := by
  rw [rr'_apply, rr'_apply, sum_inner]
  have h1 : ∀ l, inner ℂ ((inner ℂ (r l) x : ℂ) • bb q (Fintype.card κ * i + e l))
      (∑ l', (inner ℂ (r l') y : ℂ) • bb q (Fintype.card κ * j + e l')) =
      if i = j then inner ℂ x (r l) * (inner ℂ (r l) y : ℂ) else 0 := fun l => by
    rw [inner_sum, Finset.sum_eq_single l]
    · rw [inner_smul_left, inner_smul_right, inner_bb, inner_conj_symm]
      split_ifs with h2 h3 h3
      · rw [mul_one]
      · exact absurd (add_mul_inj h2.2).1 h3
      · exact absurd ⟨rfl, by rw [h3]⟩ h2
      · rw [mul_zero, mul_zero]
    · intro l' _ hl
      rw [inner_smul_left, inner_smul_right, inner_bb, ite_eq_right, mul_zero, mul_zero]
      exact fun h2 => hl (e.injective (add_mul_inj h2.2).2).symm
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun l _ => h1 l]
  split_ifs
  · rfl
  · exact Finset.sum_const_zero

theorem inner_rr'_bb (r : κ → E') {q q' : ℕ} (e : κ ≃ Fin (Fintype.card κ)) (j i : ℕ) (x : E')
    (h : IsEmpty κ ∨ q ≠ q') :
    inner ℂ (rr' r q e j x) (bb q' i) = (0 : ℂ) := by
  rw [rr'_apply, sum_inner]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases h with h | h
  · exact h.elim l
  · rw [inner_smul_left, inner_bb, ite_eq_right fun h1 => h h1.1, mul_zero]

theorem rr'_r {r : κ → E'} (hr : Orthonormal ℂ r) (q : ℕ) (e : κ ≃ Fin (Fintype.card κ)) (j : ℕ) (l : κ) :
    rr' r q e j (r l) = bb q (Fintype.card κ * j + e l) := by
  rw [rr'_apply, Finset.sum_eq_single l]
  · rw [orthonormal_iff_ite.1 hr, ite_eq_left rfl, one_smul]
  · intro l' _ hl
    rw [orthonormal_iff_ite.1 hr, ite_eq_right hl, zero_smul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Every element of the row occurs. -/
theorem exists_rr' {r : κ → E'} (hr : Orthonormal ℂ r) (q : ℕ) (e : κ ≃ Fin (Fintype.card κ)) (h : Nonempty κ) (i : ℕ) :
    ∃ j l, bb q i = rr' r q e j (r l) := by
  have hf : 0 < Fintype.card κ := Fintype.card_pos
  refine ⟨i / Fintype.card κ, e.symm ⟨i % Fintype.card κ, Nat.mod_lt _ hf⟩, ?_⟩
  rw [rr'_r hr, Equiv.apply_symm_apply]
  exact congrArg _ (Nat.div_add_mod i _).symm

theorem inner_iadj_left (V : (PiLp 2 fun _ : K => E) →ₗᵢ[ℂ] E') (x : E') (y : PiLp 2 fun _ : K => E) :
    inner ℂ (iadj V x) y = (inner ℂ x (V y) : ℂ) := by
  rw [← inner_conj_symm, inner_iadj, inner_conj_symm]

/-- **One step.** -/
theorem exists_emb_step [Nonempty K] {V : (PiLp 2 fun _ : K => E) →ₗᵢ[ℂ] E'} {r : κ → E'} (hr : Orthonormal ℂ r)
    (hV : ∀ l, iadj V (r l) = 0) (hf : Full V r) (d : EmbD E) : ∃ d' : EmbD E', EStep V r d d' := by
  obtain ⟨N, hN, c, hNK, c0, c1, c2⟩ := exists_unit (K := K)
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let w : ℕ → E' →ₗ[ℂ] ell2 := fun j =>
    ∑ i : Fin N, d.ω (N * j + i) ∘ₗ uu (c i) ∘ₗ (iadj V : E' →L[ℂ] _).toLinearMap
  have hw : ∀ j x, w j x = ∑ i : Fin N, d.ω (N * j + i) (uu (c i) (iadj V x)) := fun j x => by
    change (∑ i : Fin N, d.ω (N * j + i) ∘ₗ uu (c i) ∘ₗ (iadj V : E' →L[ℂ] _).toLinearMap) x = _
    rw [LinearMap.sum_apply]
    rfl
  have hr0 : ∀ l y, inner ℂ (r l) (V y) = (0 : ℂ) := fun l y => inner_V_r hV l y
  have hww : ∀ i j x y, inner ℂ (w i x) (w j y) = if i = j then (inner ℂ (iadj V x) (iadj V y) : ℂ) else 0 := by
    intro i j x y
    rw [hw, hw, sum_inner]
    have h1 : ∀ k : Fin N, inner ℂ (d.ω (N * i + k) (uu (c k) (iadj V x)))
        (∑ k' : Fin N, d.ω (N * j + k') (uu (c k') (iadj V y))) =
        if i = j then (inner ℂ (uu (c k) (iadj V x)) (uu (c k) (iadj V y)) : ℂ) else 0 := fun k => by
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [d.inner_ω]
        split_ifs with h2 h3 h3
        · rfl
        · exact absurd (add_mul_inj h2).1 h3
        · exact absurd (by rw [h3]) h2
        · rfl
      · intro k' _ hk
        rw [d.inner_ω, ite_eq_right fun h2 => hk (add_mul_inj h2).2.symm]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun k _ => h1 k]
    split_ifs
    · exact sum_inner_uu c2 _ _
    · exact Finset.sum_const_zero
  have hwb : ∀ j x q i, d.p ≤ q → inner ℂ (w j x) (bb q i) = (0 : ℂ) := fun j x q i hq => by
    rw [hw, sum_inner]
    exact Finset.sum_eq_zero fun k _ => d.row _ _ _ _ hq
  have hwr : ∀ i j x y, inner ℂ (w i x) (rr' r d.p e j y) = (0 : ℂ) := fun i j x y => by
    rw [rr'_apply, inner_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [inner_smul_right, hwb _ _ _ _ le_rfl, mul_zero]
  -- the copies
  have hcop : ∀ j (i : Fin N) x, d.ω (N * j + i) x =
      (w j + rr' r d.p e j) (V (WithLp.toLp 2 fun k => c i k • x)) := fun j i x => by
    have h1 : rr' r d.p e j (V (WithLp.toLp 2 fun k => c i k • x)) = 0 := by
      rw [rr'_apply]
      exact Finset.sum_eq_zero fun l _ => by rw [hr0, zero_smul]
    have h2 : ∀ i' : Fin N, uu (c i') (WithLp.toLp 2 fun k => c i k • x : PiLp 2 fun _ : K => E) =
        if i' = i then x else 0 := fun i' => by
      rw [uu_apply']
      change ∑ k, (starRingEnd ℂ) (c i' k) • c i k • x = _
      simp only [smul_smul]
      rw [← Finset.sum_smul, c1]
      split_ifs
      exacts [one_smul _ _, zero_smul _ _]
    rw [LinearMap.add_apply, h1, add_zero, hw, iadj_apply, Finset.sum_eq_single i]
    · rw [h2, ite_eq_left rfl]
    · intro i' _ hi
      rw [h2, ite_eq_right hi, map_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hwr0 : ∀ j l, (w j + rr' r d.p e j) (r l) = rr' r d.p e j (r l) := fun j l => by
    rw [LinearMap.add_apply, hw, hV, add_eq_right]
    exact Finset.sum_eq_zero fun i _ => by rw [map_zero, map_zero]
  let p' : ℕ := if Nonempty κ then d.p + 1 else d.p
  have hp' : Nonempty κ → p' = d.p + 1 := fun h => ite_eq_left h
  have hp'' : IsEmpty κ → p' = d.p := fun h => ite_eq_right (not_nonempty_iff.2 h)
  have hple : d.p ≤ p' := by
    change d.p ≤ if Nonempty κ then d.p + 1 else d.p
    split_ifs
    exacts [Nat.le_succ _, le_rfl]
  refine ⟨⟨fun j => w j + rr' r d.p e j, p', fun i j x y => ?_, fun j x q i hq => ?_, fun h h1 h2 => ?_⟩,
    ⟨N, hN, c, hNK, c0, hcop⟩, fun h => ⟨hp' h, fun i => ?_⟩, hp''⟩
  · rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, inner_add_right, hww, hwr, inner_rr',
      ← inner_conj_symm (rr' r d.p e i x), hwr, map_zero, add_zero, zero_add]
    split_ifs
    · have h1 : (inner ℂ x y : ℂ) = inner ℂ x (V (iadj V y) + ∑ l, inner ℂ (r l) y • r l) := by rw [← hf y]
      rw [h1, inner_add_right, ← inner_iadj_left, inner_sum]
      refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
      rw [inner_smul_right, mul_comm]
    · rw [add_zero]
  · rw [LinearMap.add_apply, inner_add_left, hwb _ _ _ _ (hple.trans hq), zero_add]
    refine inner_rr'_bb r e j i x ?_
    rcases isEmpty_or_nonempty κ with h | h
    · exact Or.inl h
    · rw [hp' h] at hq
      exact Or.inr (Nat.ne_of_lt hq)
  · refine d.full h (fun j x => ?_) fun q i hq => ?_
    · have h3 := hcop (j / N) ⟨j % N, Nat.mod_lt _ hN⟩ x
      rw [show N * (j / N) + ((⟨j % N, Nat.mod_lt _ hN⟩ : Fin N) : ℕ) = j from Nat.div_add_mod j N] at h3
      rw [h3]
      exact h1 _ _
    · rcases isEmpty_or_nonempty κ with h3 | h3
      · exact h2 q i (by rw [hp'' h3]; exact hq)
      · rcases hq.eq_or_lt with rfl | h4
        · obtain ⟨j, l, h5⟩ := exists_rr' hr d.p e h3 i
          rw [h5, ← hwr0]
          exact h1 _ _
        · exact h2 q i (by rw [hp' h3]; exact h4)
  · obtain ⟨j, l, h1⟩ := exists_rr' hr d.p e h i
    exact ⟨j, l, by rw [h1, ← hwr0]⟩

/-- **The start.** -/
theorem exists_emb_start (h : 0 < Module.finrank ℂ E) : ∃ d : EmbD E, d.p = 1 := by
  let b := stdOrthonormalBasis ℂ E
  have hne : Nonempty (Fin (Module.finrank ℂ E)) := ⟨⟨0, h⟩⟩
  let e := Fintype.equivFin (Fin (Module.finrank ℂ E))
  refine ⟨⟨rr' b 0 e, 1, fun i j x y => ?_, fun j x q i hq => ?_, fun h h1 h2 => ?_⟩, rfl⟩
  · rw [inner_rr', b.sum_inner_mul_inner]
  · exact inner_rr'_bb _ e j i x (Or.inr (Nat.ne_of_lt hq))
  · refine eq_zero_of_bb fun q i => ?_
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · obtain ⟨j, l, h3⟩ := exists_rr' b.orthonormal 0 e hne i
      rw [h3]
      exact h1 _ _
    · exact h2 q i hq

end Step

end FinInv.Tree
