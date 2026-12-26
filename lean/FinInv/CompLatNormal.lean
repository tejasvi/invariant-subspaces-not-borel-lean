import FinInv.CompLatJoin
import FinInv.CompLatCopies

/-!
# Lemma 4.5

T. S. Tomar, "Compact lattices of invariant subspaces", version 3.

* `Pre`, `exists_pre`: **Lemma 4.5**. For a finite set `K` there are a space `F` with two isometries `e σ` of the
  orthogonal sum `D^K` with orthogonal ranges and a cyclic nilpotent operator `W` on `F` that is close to an operator
  that acts on these copies as `z`; `Z₀` is the part of this operator on the orthogonal complement. The polynomials in
  `W` can act on the copies almost like given elements of `Adm z c`. If the component of `ξ` in the range of `e false`
  is not `0`, then every vector in the range of `e true` is of the form `q(W) ξ` with `z² ∣ q`. The normal part and
  the polynomials that are small on `Σ` are added in `FinInv/CompLatAppend.lean`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 FinInv.ContLat ISP.Base41 Classical

section Pre

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]

/-- Lemma 4.5. -/
structure Pre (K : Type) [Fintype K] (z : D →L[ℂ] D) (c h ζ : ℝ) where
  /-- The space. -/
  F : Type
  [grp : NormedAddCommGroup F]
  [inn : InnerProductSpace ℂ F]
  [fin : FiniteDimensional ℂ F]
  /-- The operator. -/
  W : F →L[ℂ] F
  /-- The cyclic vector. -/
  w : Unit → F
  /-- The dimension. -/
  m : ℕ
  lev : IsLevel W w m
  dim : 2 * Module.finrank ℂ D ≤ m
  /-- The copies. -/
  e : Bool → (PiLp 2 fun _ : K => D) →ₗᵢ[ℂ] F
  orth : ∀ x y, inner ℂ (e false x) (e true y) = 0
  /-- The part on the orthogonal complement. -/
  Z₀ : F →L[ℂ] F
  norm_Z₀ : ‖Z₀‖ ≤ h
  Z₀_e : ∀ σ x, Z₀ (e σ x) = 0
  e_Z₀ : ∀ σ x, iadj (e σ) (Z₀ x) = 0
  near : ‖W - (∑ σ, cj (e σ) (bd fun _ => z) + Z₀)‖ ≤ ζ
  lift : ∃ C : ℝ, ∀ g : Bool → K → ℂ[X], (∀ σ k, g σ k ∈ Adm z c) →
    ∃ q : ℂ[X], X ^ 2 ∣ q ∧ wt q ≤ C ∧ ‖aeval W q - ∑ σ, cj (e σ) (bd fun k => aeval z (g σ k))‖ ≤ ζ
  reach : ∀ ξ y, iadj (e false) ξ ≠ 0 → ∃ q : ℂ[X], X ^ 2 ∣ q ∧ aeval W q ξ = e true y

attribute [instance] Pre.grp Pre.inn Pre.fin

/-- The isometry of `D^K` that is given by orthogonal copies. -/
noncomputable def sumEm {K ι F : Type} [Fintype K] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (em : ι → D →ₗᵢ[ℂ] F) (j : K → ι) (hj : Function.Injective j)
    (horth : ∀ i j x y, i ≠ j → inner ℂ (em i x) (em j y) = 0) : (PiLp 2 fun _ : K => D) →ₗᵢ[ℂ] F where
  toFun x := ∑ k, em (j k) (x k)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => map_add (em (j k)) (x k) (y k)
  map_smul' c x := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul (em (j k)) c (x k)
  norm_map' x := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 : inner ℂ (∑ k, em (j k) (x k)) (∑ k, em (j k) (x k)) = inner ℂ x x := by
      rw [sum_inner, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_sum, Finset.sum_eq_single k]
      · exact (em (j k)).inner_map_map _ _
      · exact fun l _ hl => horth _ _ _ _ fun h => hl (hj h).symm
      · exact fun h => absurd (Finset.mem_univ _) h
    have h2 := congrArg (RCLike.re : ℂ → ℝ) h1
    rwa [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2

section SumEm

variable {K ι F : Type} [Fintype K] [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {em : ι → D →ₗᵢ[ℂ] F} {j : K → ι} (hj : Function.Injective j)
  (horth : ∀ i j x y, i ≠ j → inner ℂ (em i x) (em j y) = 0)

theorem sumEm_apply (x : PiLp 2 fun _ : K => D) : sumEm em j hj horth x = ∑ k, em (j k) (x k) := rfl

theorem iadj_sumEm (x : F) (k : K) : iadj (sumEm em j hj horth) x k = iadj (em (j k)) x := by
  have h1 : iadj (sumEm em j hj horth) x = WithLp.toLp 2 fun k => iadj (em (j k)) x := ext_inner_left ℂ fun y => by
    rw [inner_iadj, sumEm_apply, sum_inner, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => (inner_iadj _ _ _).symm
  rw [h1]

/-- The operators on the copies in terms of `sumEm`. -/
theorem cj_sumEm (G : K → D →L[ℂ] D) :
    cj (sumEm em j hj horth) (bd G) = ∑ i, cj (em i) (if h : ∃ k, j k = i then G h.choose else 0) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [cj_apply, sumEm_apply, sum_apply]
  have h1 : ∀ k, (if h : ∃ l, j l = j k then G h.choose else 0) = G k := fun k => by
    have h2 : ∃ l, j l = j k := ⟨k, rfl⟩
    rw [dite_eq_left h2, hj h2.choose_spec]
  have h2 : ∑ k, em (j k) (bd G (iadj (sumEm em j hj horth) x) k) = ∑ i ∈ Finset.univ.image j,
      cj (em i) (if h : ∃ k, j k = i then G h.choose else 0) x := by
    rw [Finset.sum_image fun k _ l _ h => hj h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [bd_apply, iadj_sumEm, h1, cj_apply]
  rw [h2]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [dite_eq_right fun h => hi (Finset.mem_image.2 ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩), cj_zero]
  rfl

end SumEm

/-- The projection onto the orthogonal complement of the ranges of two isometries does not increase norms. -/
theorem norm_sub_sum_le {V F : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {e : Bool → V →ₗᵢ[ℂ] F}
    (horth : ∀ x y, inner ℂ (e false x) (e true y) = 0) (x : F) : ‖x - ∑ σ, e σ (iadj (e σ) x)‖ ≤ ‖x‖ := by
  set p := ∑ σ, e σ (iadj (e σ) x) with hp
  have h1 : inner ℂ p (x - p) = 0 := by
    have h2 : ∀ σ y, inner ℂ (e σ y) (x - p) = 0 := fun σ y => by
      have h3 : inner ℂ (e σ y) p = inner ℂ (e σ y) x := by
        rw [hp, inner_sum, Fintype.sum_bool]
        have h4 : ∀ x y, inner ℂ (e true x) (e false y) = 0 := fun x y => by rw [← inner_conj_symm, horth, map_zero]
        cases σ
        · rw [horth, zero_add, (e false).inner_map_map, inner_iadj]
        · rw [h4, add_zero, (e true).inner_map_map, inner_iadj]
      rw [inner_sub_right, h3, sub_self]
    rw [hp, sum_inner, ← hp]
    exact Finset.sum_eq_zero fun σ _ => h2 σ _
  have h2 := norm_add_sq (𝕜 := ℂ) p (x - p)
  rw [h1, map_zero, add_sub_cancel] at h2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  nlinarith [sq_nonneg ‖p‖]

/-- **Lemma 4.5.** -/
theorem exists_pre (K : Type) [Fintype K] {z : D →L[ℂ] D} {u : Unit → D} {d : ℕ} (hz : IsLevel z u d) {c h ζ : ℝ}
    (hc : 0 ≤ c) (hh : ‖z‖ ≤ h) (hζ : 0 < ζ) (hζ1 : ζ < 1) : Nonempty (Pre K z c h ζ) := by
  obtain ⟨T⟩ := exists_tree (c := c) hz hh (Fintype.card K) (ζ / 2) (half_pos hζ) (by linarith)
  obtain ⟨j⟩ : Nonempty (K ↪ T.ι) := Function.Embedding.nonempty_of_card_le T.lt_card.le
  have hh0 : 0 ≤ h := (norm_nonneg _).trans hh
  obtain ⟨N, W', hW', -, hreach, -, -, -, -, h1, C, -, h2⟩ := exists_lift_high T.lev hζ hζ1
  obtain ⟨C₀, h3⟩ := T.lift
  have hcard2 : Fintype.card (Unit × Bool) = 2 := by decide
  let E := sumEm T.em j j.injective T.orth
  let jx : Bool → Fin (N + 1 + 1) := fun σ => if σ then Fin.last (N + 1) else 0
  let e : Bool → (PiLp 2 fun _ : K => D) →ₗᵢ[ℂ] Cop T.F (N + 1) := fun σ => (emL (jx σ)).comp E
  have he : ∀ σ x, iadj (e σ) x = iadj E (x (jx σ)) := fun σ x => by
    change iadj ((emL (jx σ)).comp E) x = _
    rw [iadj_comp, iadj_emL]
  have horth : ∀ x y, inner ℂ (e false x) (e true y) = 0 := fun x y => by
    refine (Cop.inner_emb (E := T.F) _ (Fin.last (N + 1)) (E y)).trans ?_
    change inner ℂ ((emb 0 (E x) : Cop T.F (N + 1)) (Fin.last (N + 1))) (E y) = 0
    rw [emb_ne (last_ne_zero N), inner_zero_left]
  -- the operator that acts on the copies as `z`
  let Zt := xop T.Z (N + 1)
  have hZt : ‖Zt‖ ≤ h := norm_dg_le hh0 fun _ => T.norm_Z
  have hZE : ∀ x, T.Z (E x) = E (bd (fun _ => z) x) := fun x => by
    rw [sumEm_apply, sumEm_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => T.Z_em _ _
  have hEZ : ∀ x, iadj E (T.Z x) = bd (fun _ => z) (iadj E x) := fun x => piLp_ext fun k => by
    rw [iadj_sumEm, T.em_Z, bd_apply, iadj_sumEm]
  have hZe : ∀ σ x, Zt (e σ x) = e σ (bd (fun _ => z) x) := fun σ x => by
    change xop T.Z (N + 1) (emb (jx σ) (E x)) = emb (jx σ) (E (bd (fun _ => z) x))
    rw [← hZE]
    refine Cop.ext fun k => ?_
    rw [xop_apply]
    by_cases hk : k = jx σ
    · rw [hk, emb_self, emb_self]
    · rw [emb_ne hk, emb_ne hk, map_zero]
  have heZ : ∀ σ x, iadj (e σ) (Zt x) = bd (fun _ => z) (iadj (e σ) x) := fun σ x => by
    rw [he, he, ← hEZ]
    rfl
  let Z₀ : Cop T.F (N + 1) →L[ℂ] Cop T.F (N + 1) := Zt - ∑ σ, cj (e σ) (bd fun _ => z)
  have hZ₀ : ∀ x, Z₀ x = Zt (x - ∑ σ, e σ (iadj (e σ) x)) := fun x => by
    change Zt x - (∑ σ, cj (e σ) (bd fun _ => z)) x = _
    rw [sum_apply, map_sub, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => ((hZe σ _).trans rfl).symm
  have hdist : ‖W' - Zt‖ ≤ ζ := by
    have e1 : W' - Zt = (W' - xop T.W (N + 1)) + xop (T.W - T.Z) (N + 1) := by
      refine ContinuousLinearMap.ext fun x => Cop.ext fun k => ?_
      change W' x k - T.Z (x k) = (W' x k - T.W (x k)) + (T.W (x k) - T.Z (x k))
      abel
    rw [e1]
    have h4 : ‖xop (T.W - T.Z) (N + 1)‖ ≤ ζ / 2 := norm_dg_le (by linarith) fun _ => T.near
    refine (norm_add_le _ _).trans ?_
    linarith
  refine ⟨{ F := Cop T.F (N + 1), W := W', w := fun i => emb 0 (T.w i), m := (N + 2) * T.m, lev := hW', dim := ?_,
            e := e, orth := horth, Z₀ := Z₀, norm_Z₀ := ?_, Z₀_e := fun σ x => ?_, e_Z₀ := fun σ x => ?_, near := ?_,
            lift := ⟨C, fun g hg => ?_⟩, reach := fun ξ y hξ => ?_ }⟩
  · have h4 : Module.finrank ℂ D ≤ T.m := by
      have h5 : Nonempty T.ι := Fintype.card_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) T.lt_card)
      obtain ⟨i⟩ := h5
      have h6 := LinearMap.finrank_le_finrank_of_injective (f := (T.em i).toLinearMap) (T.em i).injective
      rwa [T.lev.finrank, Fintype.card_unit, one_mul] at h6
    nlinarith
  · refine ContinuousLinearMap.opNorm_le_bound _ hh0 fun x => ?_
    rw [hZ₀]
    exact (Zt.le_opNorm _).trans (mul_le_mul hZt (norm_sub_sum_le horth x) (norm_nonneg _) hh0)
  · rw [hZ₀]
    have h4 : e σ x - ∑ σ', e σ' (iadj (e σ') (e σ x)) = 0 := by
      rw [Finset.sum_eq_single σ]
      · rw [iadj_apply, sub_self]
      · intro σ' _ h5
        rw [iadj_e horth, ite_eq_right h5, map_zero]
      · exact fun h5 => absurd (Finset.mem_univ _) h5
    rw [h4, map_zero]
  · rw [hZ₀, heZ, map_sub, map_sum, Finset.sum_eq_single σ]
    · rw [iadj_apply, sub_self, map_zero]
    · intro σ' _ h5
      rw [iadj_e horth, ite_eq_right h5.symm]
    · exact fun h5 => absurd (Finset.mem_univ _) h5
  · have h4 : ∑ σ, cj (e σ) (bd fun _ => z) + Z₀ = Zt := add_sub_cancel _ _
    rw [h4]
    exact hdist
  · let g' : Bool → T.ι → ℂ[X] := fun σ i => if h : ∃ k, j k = i then g σ h.choose else 0
    have hg' : ∀ σ i, g' σ i ∈ Adm z c := fun σ i => by
      change (if h : ∃ k, j k = i then g σ h.choose else 0) ∈ Adm z c
      split_ifs
      · exact hg σ _
      · exact zero_mem_Adm z hc
    have h4 : ∀ σ, ∃ U ∈ T.lev.WW (Fintype.card (Unit × Bool)),
        ‖U - cj E (bd fun k => aeval z (g σ k))‖ ≤ ζ / 2 := fun σ => by
      obtain ⟨q, hq1, -, hq2⟩ := h3 (g' σ) (hg' σ)
      have h5 := norm_sum_cj_le T.orth (G := fun i => aeval z (g' σ i)) (c := 1 / 2) (by norm_num) fun i =>
        (hg' σ i).2.2
      have h6 : ∑ i, cj (T.em i) (aeval z (g' σ i)) = cj E (bd fun k => aeval z (g σ k)) := by
        rw [cj_sumEm]
        refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
        change aeval z (if h : ∃ k, j k = i then g σ h.choose else 0) = _
        split_ifs
        · rfl
        · exact map_zero _
      refine ⟨aeval T.W q, T.lev.aeval_mem_WW (by rw [hcard2]; exact hq1) ?_, by rw [← h6]; exact hq2⟩
      have h7 : ‖aeval T.W q‖ ≤ ‖aeval T.W q - ∑ i, cj (T.em i) (aeval z (g' σ i))‖ +
          ‖∑ i, cj (T.em i) (aeval z (g' σ i))‖ := by
        simpa using norm_add_le (aeval T.W q - ∑ i, cj (T.em i) (aeval z (g' σ i)))
          (∑ i, cj (T.em i) (aeval z (g' σ i)))
      linarith
    choose U hU1 hU2 using h4
    obtain ⟨q, hq1, hq2, hq3⟩ := h2 (U false) (hU1 false) (U true) (hU1 true)
    refine ⟨q, (pow_dvd_pow X (by omega)).trans hq1, hq2, ?_⟩
    have e1 : ∑ σ, cj (e σ) (bd fun k => aeval z (g σ k)) =
        dl (N + 1) (cj E (bd fun k => aeval z (g false k))) (cj E (bd fun k => aeval z (g true k))) := by
      rw [dl_eq, Fintype.sum_bool]
      refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
      · exact cj_comp E (emL (jx false)) _
      · exact cj_comp E (emL (jx true)) _
    have e2 : ∀ (U U' V V' : T.F →L[ℂ] T.F), dl (N + 1) U U' - dl (N + 1) V V' = dl (N + 1) (U - V) (U' - V') :=
      fun U U' V V' => by
        rw [dl_eq, dl_eq, dl_eq, cj_sub, cj_sub]
        abel
    rw [e1]
    have h5 := norm_dl_le (m := N + 1) (by linarith) (hU2 false) (hU2 true)
    rw [← e2] at h5
    refine (norm_sub_le_norm_sub_add_norm_sub _ (dl (N + 1) (U false) (U true)) _).trans ?_
    linarith
  · have h4 : ξ 0 ≠ 0 := fun h5 => hξ (by
      rw [he]
      change iadj E (ξ 0) = 0
      rw [h5, map_zero])
    have hpr : ∀ x : T.F, T.lev.pr () x = x := fun x => by
      have h5 := T.lev.sum_pr_apply x
      rwa [Fintype.univ_unit, Finset.sum_singleton] at h5
    obtain ⟨q, hq1, hq2⟩ := hreach () ξ (E y) (Cop.ext fun k => by rw [pg_apply, hpr]) h4 (hpr _)
    exact ⟨q, by rwa [hcard2] at hq1, hq2⟩

end Pre

end FinInv.CompLat
