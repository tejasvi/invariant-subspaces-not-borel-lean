import FinInv.ContLatSplit

/-!
# The graph step for one relation: linear algebra

`column_step`: let `W`, `w` be a level on `F` with blocks of dimension `M`, let `i, j₀ ∈ I`, and let `J₀ ⊂ I` be a
finite set with `j₀ ∉ J₀`. There is a level `S'` close to `W ⊕ 0` on a larger space `E' ⊇ F` with the same index set and
with blocks of dimension `2 M` that contain the old blocks, such that:
* every `x` in the block `i` of `F` is within `ϱ ‖x‖` of a sum of vectors `g_j` of the blocks `j ∈ {j₀} ∪ J₀` of `E'`;
* let `P' ⊂ P` be sets of indices such that `i ∈ P` if `{j₀} ∪ J₀ ⊂ P'`. For every `u ∈ F` orthogonal to the blocks
  `j ∈ P` of `F` there is `u' ∈ E'` orthogonal to the blocks `j ∈ P'` of `E'` with `‖u' - u‖ ≤ β ‖u‖`.

This is the graph step of T. S. Tomar, "Continuous lattices of invariant subspaces", version 2, Subsection 4.2, for one
relation `i ≤ sup J`, `J = {j₀} ∪ J₀`. The paper credits the step to H. Liu and Q. Guo, and the relations with an
arbitrary finite set `J` to H. Liu, Q. Guo and K. Deng. The arrangement here is different: instead of a sum that
telescopes along an enumeration of `J`, only the block `j₀` is linked to the other ones.

Construction. `E' = F ⊕ R`, where `R` has an orthonormal basis `r_{j,l}`, `j ∈ I`, `l < M`. To the block `j` the vectors
`z_{j,l}`, `l < M`, are added, where `z_{j,l} = r_{j,l}` for `j ≠ j₀` and
`z_{j₀,l} = t s^{-l} W^l w_i - ∑_{k ∈ J₀} r_{k,l} + η r_{j₀,l}`. So `z_{j₀,l} + ∑_{k ∈ J₀} z_{k,l}` is close to
`t s^{-l} W^l w_i`. If `j₀ ∈ P'` and `k ∈ J₀ ∖ P'`, then `u' = u + ∑_l c_l r_{k,l}` with `c_l = t s^{-l} ⟨W^l w_i, u⟩`;
otherwise `u' = u`. The operator `S'` is `W` on `F`, but it maps the last vector `W^{M-1} w_j` of a block to
`ε z_{j,0}`, and it maps `z_{j,l}` to `s z_{j,l+1}`. The constants are chosen in the order `s`, `t`, `η`, `ε`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.ContLat

open Polynomial ISP.Base41

variable {I : Type} [Fintype I] [DecidableEq I] {F E' : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']

/-- The vectors that are added to the blocks. -/
noncomputable def zv (V : F →ₗᵢ[ℂ] E') (r : I → ℕ → E') (W : F →L[ℂ] F) (w : I → F) (i j₀ : I) (J₀ : Finset I)
    (s t η : ℝ) (j : I) (l : ℕ) : E' :=
  if j = j₀ then ((t : ℂ) * ((s : ℂ) ^ l)⁻¹) • V ((W ^ l) (w i)) - ∑ k ∈ J₀, r k l + (η : ℂ) • r j₀ l else r j l

/-- The chains of the new level. -/
noncomputable def gv (V : F →ₗᵢ[ℂ] E') (r : I → ℕ → E') (W : F →L[ℂ] F) (w : I → F) (i j₀ : I) (J₀ : Finset I) (M : ℕ)
    (s t η : ℝ) (j : I) (l : ℕ) : E' :=
  if l < M then V ((W ^ l) (w j)) else zv V r W w i j₀ J₀ s t η j (l - M)

variable {V : F →ₗᵢ[ℂ] E'} {r : I → ℕ → E'} {W : F →L[ℂ] F} {w : I → F} {M : ℕ} {i j₀ : I} {J₀ : Finset I} {s t η : ℝ}

theorem gv_lt {j : I} {l : ℕ} (hl : l < M) : gv V r W w i j₀ J₀ M s t η j l = V ((W ^ l) (w j)) := ite_eq_left hl

theorem gv_add (j : I) (l : ℕ) : gv V r W w i j₀ J₀ M s t η j (M + l) = zv V r W w i j₀ J₀ s t η j l := by
  unfold gv
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem zv_ne {j : I} (hj : j ≠ j₀) (l : ℕ) : zv V r W w i j₀ J₀ s t η j l = r j l := ite_eq_right hj

theorem zv_self (l : ℕ) : zv V r W w i j₀ J₀ s t η j₀ l =
    ((t : ℂ) * ((s : ℂ) ^ l)⁻¹) • V ((W ^ l) (w i)) - ∑ k ∈ J₀, r k l + (η : ℂ) • r j₀ l := ite_eq_left rfl

theorem gv_span (hW : IsLevel W w M) (D : ExtData V r M) (hηc : (η : ℂ) ≠ 0) (hj₀ : j₀ ∉ J₀) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun q : I × Fin (2 * M) => gv V r W w i j₀ J₀ M s t η q.1 q.2) := by
  set Sp := Submodule.span ℂ (Set.range fun q : I × Fin (2 * M) => gv V r W w i j₀ J₀ M s t η q.1 q.2) with hSp
  have h0 : ∀ j l, l < 2 * M → gv V r W w i j₀ J₀ M s t η j l ∈ Sp := fun j l hl =>
    Submodule.subset_span ⟨(j, ⟨l, hl⟩), rfl⟩
  have hV : ∀ x, V x ∈ Sp := fun x => by
    rw [← hW.sum_pr_apply x, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨a, ha⟩ := block_eq_sum hW (hW.pr_idem j x)
    rw [ha, map_sum]
    refine Submodule.sum_mem _ fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    have h1 := h0 j l (by omega)
    rw [gv_lt hl'] at h1
    rw [map_smul]
    exact Submodule.smul_mem _ _ h1
  have hz : ∀ j l, l < M → zv V r W w i j₀ J₀ s t η j l ∈ Sp := fun j l hl => by
    have h1 := h0 j (M + l) (by omega)
    rwa [gv_add] at h1
  have hr' : ∀ j ≠ j₀, ∀ l < M, r j l ∈ Sp := fun j hj l hl => by
    have h1 := hz j l hl
    rwa [zv_ne hj] at h1
  have hr : ∀ j l, l < M → r j l ∈ Sp := fun j l hl => by
    by_cases hj : j = j₀
    · have h1 := hz j₀ l hl
      rw [zv_self] at h1
      have h2 : ∑ k ∈ J₀, r k l ∈ Sp := Submodule.sum_mem _ fun k hk =>
        hr' k (fun h => hj₀ (h ▸ hk)) l hl
      have h3 := Sp.sub_mem h1 (Sp.sub_mem (Sp.smul_mem ((t : ℂ) * ((s : ℂ) ^ l)⁻¹) (hV ((W ^ l) (w i)))) h2)
      rw [add_sub_cancel_left] at h3
      rw [hj]
      exact (Sp.smul_mem_iff hηc).1 h3
    · exact hr' j hj l hl
  intro e _
  obtain ⟨x, c, rfl⟩ := D.span e
  exact Sp.add_mem (hV x) (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l hl =>
    Sp.smul_mem _ (hr j l (Finset.mem_range.1 hl)))

theorem gv_card (hW : IsLevel W w M) (D : ExtData V r M) : Fintype.card I * (2 * M) = Module.finrank ℂ E' := by
  rw [D.finrank, hW.finrank]
  ring

/-- The operator that links the old part and the new part of each block. -/
theorem exists_link_op' (hW : IsLevel W w M) (D : ExtData V r M) (hηc : (η : ℂ) ≠ 0) (hj₀ : j₀ ∉ J₀) :
    ∃ G : E' →L[ℂ] E', ∀ j l, l < 2 * M → G (gv V r W w i j₀ J₀ M s t η j l) =
      if l + 1 = M then zv V r W w i j₀ J₀ s t η j 0 else 0 := by
  let Bb := basisOfTopLeSpanOfCardEqFinrank (fun q : I × Fin (2 * M) => gv V r W w i j₀ J₀ M s t η q.1 q.2)
    (gv_span hW D hηc hj₀) (by rw [← gv_card hW D, Fintype.card_prod, Fintype.card_fin])
  let g : I × Fin (2 * M) → E' := fun q => if (q.2 : ℕ) + 1 = M then zv V r W w i j₀ J₀ s t η q.1 0 else 0
  refine ⟨LinearMap.toContinuousLinearMap (Bb.constr ℂ g), fun j l hl => ?_⟩
  have h1 : Bb (j, ⟨l, hl⟩) = gv V r W w i j₀ J₀ M s t η j l := by rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  have h2 := Bb.constr_basis ℂ g (j, ⟨l, hl⟩)
  rw [h1] at h2
  exact h2

/-- The shift on `R`. -/
noncomputable def shr (r : I → ℕ → E') (M : ℕ) : E' →L[ℂ] E' := shf r M fun _ l => l + 1 < M

theorem shr_r (D : ExtData V r M) (j : I) {l : ℕ} (hl : l < M) :
    shr r M (r j l) = if l + 1 < M then r j (l + 1) else 0 := shf_r D _ j hl

/-- `V W V^* + s T₀` maps `z_{j,l}` to `s z_{j,l+1}`. -/
theorem act_zv (hW : IsLevel W w M) (D : ExtData V r M) (hsc : (s : ℂ) ≠ 0) (j : I) {l : ℕ} (hl : l < M) :
    V (W (iadj V (zv V r W w i j₀ J₀ s t η j l))) + (s : ℂ) • shr r M (zv V r W w i j₀ J₀ s t η j l) =
      if l + 1 < M then (s : ℂ) • zv V r W w i j₀ J₀ s t η j (l + 1) else 0 := by
  by_cases hj : j = j₀
  · subst hj
    have h1 : iadj V (zv V r W w i j J₀ s t η j l) = ((t : ℂ) * ((s : ℂ) ^ l)⁻¹) • (W ^ l) (w i) := by
      rw [zv_self, map_add, map_sub, map_smul, map_smul, map_sum, iadj_apply, D.iadj_r, smul_zero, add_zero,
        Finset.sum_eq_zero fun k _ => D.iadj_r k l, sub_zero]
    have h2 : shr r M (zv V r W w i j J₀ s t η j l) =
        if l + 1 < M then -(∑ k ∈ J₀, r k (l + 1)) + (η : ℂ) • r j (l + 1) else 0 := by
      have h3 : shr r M (V ((W ^ l) (w i))) = 0 := shf_V D _ _
      rw [zv_self, map_add, map_sub, map_smul, map_smul, map_sum, h3, smul_zero, zero_sub, shr_r D j hl,
        Finset.sum_congr rfl fun k _ => shr_r D k hl]
      split_ifs
      · rfl
      · rw [Finset.sum_const_zero, neg_zero, smul_zero, add_zero]
    rw [h1, h2, map_smul, map_smul, ← pow_succ_apply]
    split_ifs with h4
    · have h5 : (s : ℂ) * ((t : ℂ) * ((s : ℂ) ^ (l + 1))⁻¹) = (t : ℂ) * ((s : ℂ) ^ l)⁻¹ := by
        rw [pow_succ', mul_inv]
        field_simp
      rw [zv_self, smul_add (s : ℂ) (_ - _), smul_sub, smul_smul (s : ℂ) ((t : ℂ) * _), h5, smul_add, smul_neg]
      abel
    · rw [pow_apply_eq_zero hW.pow (by omega), map_zero, smul_zero, smul_zero, add_zero]
  · rw [zv_ne hj, D.iadj_r, map_zero, map_zero, zero_add, shr_r D j hl]
    split_ifs
    · rw [zv_ne hj]
    · rw [smul_zero]

/-- The operator `W + s T₀ + ε G` and the first vectors of the chains form a level. -/
theorem graph_level (hW : IsLevel W w M) (D : ExtData V r M) {ε : ℝ} (hsc : (s : ℂ) ≠ 0) (hηc : (η : ℂ) ≠ 0)
    (hεc : (ε : ℂ) ≠ 0) (hj₀ : j₀ ∉ J₀) {G S' : E' →L[ℂ] E'}
    (hSa : ∀ y, S' y = V (W (iadj V y)) + (s : ℂ) • shr r M y + (ε : ℂ) • G y)
    (hG : ∀ j l, l < 2 * M → G (gv V r W w i j₀ J₀ M s t η j l) =
      if l + 1 = M then zv V r W w i j₀ J₀ s t η j 0 else 0) (hnorm : ‖S'‖ < 1) :
    ∃ h : IsLevel S' (fun j => gv V r W w i j₀ J₀ M s t η j 0) (2 * M),
      (∀ j l, l < 2 * M → h.pr j (gv V r W w i j₀ J₀ M s t η j l) = gv V r W w i j₀ J₀ M s t η j l) ∧
      ∀ j y, h.pr j y = y → ∃ a : ℕ → ℂ, y = ∑ l ∈ Finset.range (2 * M), a l • gv V r W w i j₀ J₀ M s t η j l := by
  have hM := hW.pos
  have h1 : ∀ j l, l < M → S' (gv V r W w i j₀ J₀ M s t η j l) =
      if l + 1 = M then (ε : ℂ) • zv V r W w i j₀ J₀ s t η j 0 else gv V r W w i j₀ J₀ M s t η j (l + 1) := by
    intro j l hl
    have h3 : shr r M (V ((W ^ l) (w j))) = 0 := shf_V D _ _
    rw [hSa, hG j l (by omega), gv_lt hl, iadj_apply, h3, smul_zero, add_zero, ← pow_succ_apply]
    split_ifs with h4
    · rw [pow_apply_eq_zero hW.pow h4.ge, map_zero, zero_add]
    · rw [smul_zero, add_zero, gv_lt (show l + 1 < M by omega)]
  have h2 : ∀ j l, l < M → S' (gv V r W w i j₀ J₀ M s t η j (M + l)) =
      if l + 1 < M then (s : ℂ) • gv V r W w i j₀ J₀ M s t η j (M + (l + 1)) else 0 := by
    intro j l hl
    rw [hSa, hG j (M + l) (by omega), ite_eq_right (show M + l + 1 ≠ M by omega), smul_zero, add_zero, gv_add,
      act_zv hW D hsc j hl]
    simp only [gv_add]
  refine isLevel_of_chains (S := S') (b := gv V r W w i j₀ J₀ M s t η) (by omega) (fun j l hl => ?_)
    (fun j l hl => ?_) hnorm (gv_card hW D) (gv_span hW D hηc hj₀)
  · rcases Nat.lt_or_ge l M with h3 | h3
    · by_cases h4 : l + 1 = M
      · refine ⟨ε, hεc, ?_⟩
        rw [h1 j l h3, ite_eq_left h4, h4, ← gv_add j 0, Nat.add_zero]
      · exact ⟨1, one_ne_zero, by rw [h1 j l h3, ite_eq_right h4, one_smul]⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h3
      refine ⟨s, hsc, ?_⟩
      rw [h2 j k (by omega), ite_eq_left (by omega), Nat.add_assoc]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ l by omega)
    rw [h2 j k (by omega), ite_eq_right (by omega)]

/-- The inner products of the chains with a vector orthogonal to an old block. -/
theorem inner_gv_eq_zero {j : I} {u' : E'} {l : ℕ} (h1 : ∀ l < M, inner ℂ (V ((W ^ l) (w j))) u' = 0)
    (h2 : ∀ l < M, inner ℂ (zv V r W w i j₀ J₀ s t η j l) u' = 0) (hl : l < 2 * M) :
    inner ℂ (gv V r W w i j₀ J₀ M s t η j l) u' = 0 := by
  rcases Nat.lt_or_ge l M with h3 | h3
  · rw [gv_lt h3]
    exact h1 l h3
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h3
    rw [gv_add]
    exact h2 k (by omega)

/-- The correction of a vector `u` that is orthogonal to the blocks `j ∈ P`. -/
theorem exists_corr (hW : IsLevel W w M) (D : ExtData V r M) {β : ℝ} (hβ : 0 ≤ β) (hs0 : 0 < s) (ht0 : 0 ≤ t)
    (ht : t * ∑ l ∈ Finset.range M, (s ^ l)⁻¹ * ‖(W ^ l) (w i)‖ ≤ β) (hj₀ : j₀ ∉ J₀) {P P' : I → Prop}
    (hPP : ∀ j, P' j → P j) (hPi : P' j₀ → (∀ j ∈ J₀, P' j) → P i) {u : F}
    (hu : ∀ j, P j → ∀ g, hW.pr j g = g → inner ℂ g u = 0) :
    ∃ u' : E', (∀ j, P' j → ∀ l < 2 * M, inner ℂ (gv V r W w i j₀ J₀ M s t η j l) u' = 0) ∧ ‖u' - V u‖ ≤ β * ‖u‖ := by
  have hub : ∀ j, P j → ∀ l, inner ℂ ((W ^ l) (w j)) u = 0 := fun j hj l =>
    hu j hj _ (by rw [hW.pr_pow, ite_eq_left rfl])
  have hzero : ∀ j, (∀ l, inner ℂ ((W ^ l) (w j)) u = 0) → ∀ y : E', (∀ x, inner ℂ (V x) y = 0) →
      ∀ l < M, inner ℂ (V ((W ^ l) (w j))) (V u + y) = 0 := fun j hj y hy l _ => by
    rw [inner_add_right, V.inner_map_map, hj l, hy, add_zero]
  by_cases hc : P' j₀ ∧ ∃ k ∈ J₀, ¬ P' k
  · obtain ⟨hj, k, hk, hkP⟩ := hc
    set c : ℕ → ℂ := fun l => ((t : ℂ) * ((s : ℂ) ^ l)⁻¹) * inner ℂ ((W ^ l) (w i)) u with hc
    set y : E' := ∑ l ∈ Finset.range M, c l • r k l with hy
    have hVy : ∀ x, inner ℂ (V x) y = 0 := fun x => by
      rw [hy, inner_sum]
      exact Finset.sum_eq_zero fun l _ => by rw [inner_smul_right, D.perp, mul_zero]
    have hry : ∀ j l, l < M → inner ℂ (r j l) y = if j = k then c l else 0 := fun j l hl => by
      rw [hy, inner_sum]
      by_cases hjk : j = k
      · rw [ite_eq_left hjk, Finset.sum_eq_single l]
        · rw [inner_smul_right, D.ortho j k l l hl hl, ite_eq_left ⟨hjk, rfl⟩, mul_one]
        · intro l' hl' hne
          rw [inner_smul_right, D.ortho j k l l' hl (Finset.mem_range.1 hl'), ite_eq_right (fun h => hne h.2.symm),
            mul_zero]
        · intro h
          exact absurd (Finset.mem_range.2 hl) h
      · rw [ite_eq_right hjk]
        refine Finset.sum_eq_zero fun l' hl' => ?_
        rw [inner_smul_right, D.ortho j k l l' hl (Finset.mem_range.1 hl'), ite_eq_right (fun h => hjk h.1), mul_zero]
    have hrV : ∀ j l, inner ℂ (r j l) (V u) = 0 := fun j l => D.perp' j l u
    refine ⟨V u + y, fun j hjP l hl => inner_gv_eq_zero (hzero j (hub j (hPP j hjP)) y hVy) (fun l hl => ?_) hl, ?_⟩
    · by_cases hjj : j = j₀
      · subst hjj
        have hjk : j ≠ k := fun h => hkP (h ▸ hj)
        have h3 : inner ℂ (∑ k' ∈ J₀, r k' l) (V u + y) = c l := by
          rw [sum_inner, Finset.sum_eq_single k]
          · rw [inner_add_right, hrV, hry k l hl, ite_eq_left rfl, zero_add]
          · intro k' _ hne
            rw [inner_add_right, hrV, hry k' l hl, ite_eq_right hne, zero_add]
          · intro h
            exact absurd hk h
        rw [zv_self, inner_add_left, inner_sub_left, h3, inner_smul_left, inner_smul_left, inner_add_right (r j l), hrV,
          hry j l hl, ite_eq_right hjk, add_zero, mul_zero, add_zero, inner_add_right, V.inner_map_map, hVy, add_zero,
          map_mul, map_inv₀, map_pow, Complex.conj_ofReal, Complex.conj_ofReal, hc, sub_self]
      · rw [zv_ne hjj, inner_add_right, hrV, hry j l hl, ite_eq_right (fun h : j = k => hkP (h ▸ hjP)), add_zero]
    · rw [add_sub_cancel_left, hy]
      refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ht (norm_nonneg u)))
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun l hl => ?_
      have h4 : 0 ≤ t * (s ^ l)⁻¹ := by positivity
      rw [norm_smul, D.norm_r k (Finset.mem_range.1 hl), mul_one, hc]
      dsimp only
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht0,
        Real.norm_of_nonneg hs0.le]
      have h5 := mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) ((W ^ l) (w i)) u) h4
      linarith
  · refine ⟨V u + 0, fun j hjP l hl => inner_gv_eq_zero (hzero j (hub j (hPP j hjP)) 0 fun x => inner_zero_right _)
      (fun l hl => ?_) hl, by rw [add_zero, sub_self, norm_zero]; positivity⟩
    rw [add_zero]
    by_cases hjj : j = j₀
    · subst hjj
      have h3 : P i := hPi hjP fun k hk => by
        by_contra h
        exact hc ⟨hjP, k, hk, h⟩
      have h4 : inner ℂ (∑ k ∈ J₀, r k l) (V u) = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun k _ => D.perp' k l u
      rw [zv_self, inner_add_left, inner_sub_left, h4, inner_smul_left, inner_smul_left, D.perp', V.inner_map_map,
        hub i h3 l, mul_zero, mul_zero, sub_zero, add_zero]
    · rw [zv_ne hjj]
      exact D.perp' j l u

/-- The coordinates of the vectors of the block `i`. -/
theorem exists_coeff' (hW : IsLevel W w M) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ i x, hW.pr i x = x → ∃ a : ℕ → ℂ, x = ∑ l ∈ Finset.range M, a l • (W ^ l) (w i) ∧
      ∀ l < M, ‖a l‖ ≤ c₁ * ‖x‖ := by
  let φ : I × Fin M → F →L[ℂ] ℂ := fun q => LinearMap.toContinuousLinearMap (hW.basis.coord q)
  have hφ : ∀ q q', φ q ((W ^ (q'.2 : ℕ)) (w q'.1)) = if q' = q then 1 else 0 := fun q q' => by
    change hW.basis.coord q ((W ^ (q'.2 : ℕ)) (w q'.1)) = _
    rw [← hW.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  refine ⟨∑ q, ‖φ q‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun i x hx => ?_⟩
  obtain ⟨a, ha⟩ := block_eq_sum hW hx
  refine ⟨a, ha, fun l hl => ?_⟩
  have h3 : φ (i, ⟨l, hl⟩) x = a l := by
    conv_lhs => rw [ha]
    rw [map_sum, Finset.sum_eq_single l]
    · rw [map_smul, hφ (i, ⟨l, hl⟩) (i, ⟨l, hl⟩), ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro k hk hne
      have h4 : ((i, ⟨k, Finset.mem_range.1 hk⟩) : I × Fin M) ≠ (i, ⟨l, hl⟩) := fun e =>
        hne (Fin.ext_iff.1 (Prod.ext_iff.1 e).2)
      rw [map_smul, hφ (i, ⟨l, hl⟩) (i, ⟨k, Finset.mem_range.1 hk⟩), ite_eq_right h4, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 hl) h
  rw [← h3]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.single_le_sum (f := fun q => ‖φ q‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

/-- A vector `x` of the block `i` is close to the sum of the vectors `∑ a_l t⁻¹ s^l z_{j,l}`, `j ∈ {j₀} ∪ J₀`. -/
theorem norm_sub_zv_le (D : ExtData V r M) {c₁ : ℝ} (hs0 : 0 < s) (ht0 : 0 < t) (hη0 : 0 ≤ η) (hj₀ : j₀ ∉ J₀) {x : F}
    {a : ℕ → ℂ} (hx : x = ∑ l ∈ Finset.range M, a l • (W ^ l) (w i)) (ha : ∀ l < M, ‖a l‖ ≤ c₁ * ‖x‖) :
    ‖V x - (∑ l ∈ Finset.range M, (a l * ((t : ℂ)⁻¹ * (s : ℂ) ^ l)) • zv V r W w i j₀ J₀ s t η j₀ l +
      ∑ j ∈ J₀, ∑ l ∈ Finset.range M, (a l * ((t : ℂ)⁻¹ * (s : ℂ) ^ l)) • zv V r W w i j₀ J₀ s t η j l)‖ ≤
      c₁ * (t⁻¹ * ∑ l ∈ Finset.range M, s ^ l) * η * ‖x‖ := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
  have e : V x - (∑ l ∈ Finset.range M, (a l * ((t : ℂ)⁻¹ * (s : ℂ) ^ l)) • zv V r W w i j₀ J₀ s t η j₀ l +
      ∑ j ∈ J₀, ∑ l ∈ Finset.range M, (a l * ((t : ℂ)⁻¹ * (s : ℂ) ^ l)) • zv V r W w i j₀ J₀ s t η j l) =
      -∑ l ∈ Finset.range M, (a l * ((t : ℂ)⁻¹ * (s : ℂ) ^ l) * η) • r j₀ l := by
    have h0 : V x = ∑ l ∈ Finset.range M, a l • V ((W ^ l) (w i)) := by
      conv_lhs => rw [hx]
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
    have h1 : ∑ j ∈ J₀, ∑ l ∈ Finset.range M, (a l * ((t : ℂ)⁻¹ * (s : ℂ) ^ l)) • zv V r W w i j₀ J₀ s t η j l =
        ∑ l ∈ Finset.range M, (a l * ((t : ℂ)⁻¹ * (s : ℂ) ^ l)) • ∑ j ∈ J₀, r j l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [zv_ne (fun h : j = j₀ => hj₀ (h ▸ hj))]
    rw [h0, h1, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h2 : a l * ((t : ℂ)⁻¹ * (s : ℂ) ^ l) * ((t : ℂ) * ((s : ℂ) ^ l)⁻¹) = a l := by
      have := pow_ne_zero l hsc
      field_simp
    rw [zv_self, smul_add _ (_ - _), smul_sub, smul_smul _ ((t : ℂ) * _), h2, smul_smul _ (η : ℂ)]
    abel
  rw [e, norm_neg, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  have hl' := Finset.mem_range.1 hl
  have h1 : 0 ≤ t⁻¹ * s ^ l := by positivity
  rw [norm_smul, D.norm_r _ hl', mul_one, norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg hη0,
    Real.norm_of_nonneg ht0.le]
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ha l hl') h1) hη0
  linarith

theorem exists_small_mul {c ϱ : ℝ} (hc : 0 ≤ c) (hϱ : 0 < ϱ) : ∃ η : ℝ, 0 < η ∧ c * η ≤ ϱ := by
  refine ⟨ϱ / (c + 1), by positivity, ?_⟩
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- **The graph step for one relation.** -/
theorem column_step (hW : IsLevel W w M) (i : I) {j₀ : I} {J₀ : Finset I} (hj₀ : j₀ ∉ J₀) {θ β ϱ : ℝ} (hθ : 0 < θ)
    (hβ : 0 < β) (hϱ : 0 < ϱ) :
    ∃ (E' : Type) (_ : NormedAddCommGroup E') (_ : InnerProductSpace ℂ E') (_ : FiniteDimensional ℂ E')
      (V : F →ₗᵢ[ℂ] E') (S' : E' →L[ℂ] E') (w' : I → E') (hS : IsLevel S' w' (2 * M)),
      ‖S' - cj V W‖ < θ ∧
      (∀ j x, hW.pr j x = x → hS.pr j (V x) = V x) ∧
      (∀ x, hW.pr i x = x → ∃ g : I → E', (∀ j, hS.pr j (g j) = g j) ∧ ‖V x - (g j₀ + ∑ j ∈ J₀, g j)‖ ≤ ϱ * ‖x‖) ∧
      ∀ P P' : I → Prop, (∀ j, P' j → P j) → (P' j₀ → (∀ j ∈ J₀, P' j) → P i) → ∀ u : F,
        (∀ j, P j → ∀ g, hW.pr j g = g → inner ℂ g u = 0) →
          ∃ u' : E', (∀ j, P' j → ∀ g, hS.pr j g = g → inner ℂ g u' = 0) ∧ ‖u' - V u‖ ≤ β * ‖u‖ := by
  obtain ⟨E', i1, i2, i3, V, r, D⟩ := exists_ext (I := I) F M
  have hM := hW.pos
  obtain ⟨c₁, hc₁0, hcoef⟩ := exists_coeff' hW
  have hθ'0 : 0 < min θ (1 - ‖W‖) := lt_min hθ (by linarith [hW.norm])
  obtain ⟨s, hs0, hsT⟩ := exists_small_smul (shr r M) (half_pos hθ'0)
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  obtain ⟨t, ht0, ht⟩ := exists_small_mul (c := ∑ l ∈ Finset.range M, (s ^ l)⁻¹ * ‖(W ^ l) (w i)‖)
    (Finset.sum_nonneg fun _ _ => by positivity) hβ
  obtain ⟨η, hη0, hη⟩ := exists_small_mul (c := c₁ * (t⁻¹ * ∑ l ∈ Finset.range M, s ^ l))
    (mul_nonneg hc₁0 (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))) hϱ
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη0.ne'
  obtain ⟨G, hG⟩ := exists_link_op' (i := i) (s := s) (t := t) hW D hηc hj₀
  obtain ⟨ε, hε0, hεG⟩ := exists_small_smul G (half_pos hθ'0)
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0.ne'
  have hdist : ‖(s : ℂ) • shr r M + (ε : ℂ) • G‖ < min θ (1 - ‖W‖) :=
    lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  have hnorm : ‖cj V W + (s : ℂ) • shr r M + (ε : ℂ) • G‖ < 1 := by
    have h1 := norm_add_le (cj V W) ((s : ℂ) • shr r M + (ε : ℂ) • G)
    have h2 := norm_cj_le V W
    have h3 := min_le_right θ (1 - ‖W‖)
    rw [add_assoc]
    linarith
  obtain ⟨hL, hL1, hL2⟩ := graph_level hW D hsc hηc hεc hj₀ (fun _ => rfl) hG hnorm
  have hLz : ∀ j (a : ℕ → ℂ), hL.pr j (∑ l ∈ Finset.range M, a l • zv V r W w i j₀ J₀ s t η j l) =
      ∑ l ∈ Finset.range M, a l • zv V r W w i j₀ J₀ s t η j l := fun j a => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have h1 := hL1 j (M + l) (by have := Finset.mem_range.1 hl; omega)
    rw [gv_add] at h1
    rw [map_smul, h1]
  refine ⟨E', i1, i2, i3, V, _, _, hL, ?_, fun j x hx => ?_, fun x hx => ?_, fun P P' hPP hPi u hu => ?_⟩
  · rw [add_assoc, add_sub_cancel_left]
    exact lt_of_lt_of_le hdist (min_le_left _ _)
  · obtain ⟨a, ha⟩ := block_eq_sum hW hx
    rw [ha, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    have h1 := hL1 j l (by omega)
    rw [gv_lt hl'] at h1
    rw [map_smul, map_smul, h1]
  · obtain ⟨a, ha1, ha2⟩ := hcoef i x hx
    refine ⟨fun j => ∑ l ∈ Finset.range M, (a l * ((t : ℂ)⁻¹ * (s : ℂ) ^ l)) • zv V r W w i j₀ J₀ s t η j l,
      fun j => hLz j _, ?_⟩
    exact (norm_sub_zv_le D hs0 ht0 hη0.le hj₀ ha1 ha2).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
  · obtain ⟨u', h1, h2⟩ := exists_corr (η := η) hW D hβ.le hs0 ht0.le (by rwa [mul_comm]) hj₀ hPP hPi hu
    refine ⟨u', fun j hj g hg => ?_, h2⟩
    obtain ⟨a, ha⟩ := hL2 j g hg
    rw [ha, sum_inner]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [inner_smul_left, h1 j hj l (Finset.mem_range.1 hl), mul_zero]

end FinInv.ContLat
