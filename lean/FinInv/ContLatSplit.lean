import FinInv.ContLatLift

/-!
# The splitting step: linear algebra

* `isLevel_of_chains`: if an operator `S` maps the vectors `b_{j,l}`, `l < M`, of a chain to nonzero multiples of the
  next ones and the last one to `0`, and all `b_{j,l}` span a space of dimension `|J| M`, and `‖S‖ < 1`, then `S` and
  the `b_{j,0}` form a level, whose block `j` is the span of the `b_{j,l}`.
* `split_step`: let `W`, `w` be a level on `F` with blocks of dimension `M`, let `m < M`, and let `Q_i` be the set of
  the vectors `x` of the block `i` with `W^m x = 0`. There is a level `S'`, close to `W ⊕ 0`, on a larger space `E'`
  with the index set `I ⊕ I ⊕ {*}` such that the first copy of `i` has the same block as before, the block of the second
  copy of `i` is contained in the sum of `Q_i` and of `E' ⊖ F`, every vector `x` of `Q_i` is within `ϱ ‖x‖` of this
  block, and the block `*` is orthogonal to `F`.

This is the splitting step of T. S. Tomar, "Continuous lattices of invariant subspaces", version 2, Subsection 4.1, with
one change. There the vectors close to `Q_i` are put into the block of a given index `φ(i)`; here each of them gets a
new block. So the old blocks do not change, the second copy of each `i` consists of two chains, and the block `*` of
one.

Construction. `E' = F ⊕ R`, where `R` has an orthonormal basis `r_{j,l}`, `l < M`, with `j ∈ I` or `j = *`. For the
second copy of `i` let `z_l = s^{-l} W^{M - m + l} w_i + η r_{i,l}` for `l < m` and `z_l = r_{i,l}` for `m ≤ l < M`. The
operator `S'` is `W` on `F`; it maps `z_l` to `s z_{l+1}`, but `z_{m-1}` to `ε z_m`, and `r_{*,l}` to `s r_{*,l+1}`; the
last vectors are mapped to `0`. The constants are chosen in the order `s`, `η`, `ε`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.ContLat

open Polynomial ISP.Base41

section Chains

variable {J : Type} [Fintype J] [DecidableEq J] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {b : J → ℕ → E} {M : ℕ}

theorem pow_chain (h1 : ∀ j l, l + 1 < M → ∃ t : ℂ, t ≠ 0 ∧ S (b j l) = t • b j (l + 1)) (j : J) (l : ℕ) (hl : l < M) :
    ∃ c : ℂ, c ≠ 0 ∧ (S ^ l) (b j 0) = c • b j l := by
  induction l with
  | zero => exact ⟨1, one_ne_zero, by rw [one_smul]; rfl⟩
  | succ l ih =>
    obtain ⟨c, hc, h2⟩ := ih (by omega)
    obtain ⟨t, ht, h3⟩ := h1 j l hl
    exact ⟨c * t, mul_ne_zero hc ht, by rw [pow_succ_apply, h2, map_smul, h3, smul_smul]⟩

/-- A union of chains is a level. -/
theorem isLevel_of_chains (hM : 0 < M) (h1 : ∀ j l, l + 1 < M → ∃ t : ℂ, t ≠ 0 ∧ S (b j l) = t • b j (l + 1))
    (h2 : ∀ j l, l + 1 = M → S (b j l) = 0) (hn : ‖S‖ < 1) (hc : Fintype.card J * M = Module.finrank ℂ E)
    (hs : ⊤ ≤ Submodule.span ℂ (Set.range fun q : J × Fin M => b q.1 q.2)) :
    ∃ h : IsLevel S (fun j => b j 0) M, (∀ j l, l < M → h.pr j (b j l) = b j l) ∧
      ∀ j y, h.pr j y = y → ∃ a : ℕ → ℂ, y = ∑ l ∈ Finset.range M, a l • b j l := by
  have h0 : ∀ j, (S ^ M) (b j 0) = 0 := fun j => by
    obtain ⟨c, -, h3⟩ := pow_chain h1 j (M - 1) (by omega)
    have e : M = (M - 1) + 1 := by omega
    rw [e, pow_succ_apply, h3, map_smul, h2 j _ (by omega), smul_zero]
  have hmem : ∀ j l, l < M → ∃ c : ℂ, b j l = c • (S ^ l) (b j 0) := fun j l hl => by
    obtain ⟨c, hc0, h3⟩ := pow_chain h1 j l hl
    exact ⟨c⁻¹, by rw [h3, inv_smul_smul₀ hc0]⟩
  have hpow : S ^ M = 0 := by
    have h3 : (⊤ : Submodule ℂ E) ≤ LinearMap.ker ((S ^ M : E →L[ℂ] E) : E →ₗ[ℂ] E) := by
      refine hs.trans (Submodule.span_le.2 ?_)
      rintro _ ⟨⟨j, l⟩, rfl⟩
      obtain ⟨c, h4⟩ := hmem j l l.2
      change (S ^ M) (b j l) = 0
      rw [h4, map_smul, ← pow_add_apply, add_comm, pow_add_apply, h0, map_zero, smul_zero]
    exact ContinuousLinearMap.ext fun x => h3 Submodule.mem_top
  have h : IsLevel S (fun j => b j 0) M := by
    refine IsLevel.of_span hM hpow hn hc (hs.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨⟨j, l⟩, rfl⟩
    obtain ⟨c, h4⟩ := hmem j l l.2
    change b j l ∈ _
    rw [h4]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, l), rfl⟩)
  refine ⟨h, fun j l hl => ?_, fun j y hy => ?_⟩
  · obtain ⟨c, h4⟩ := hmem j l hl
    rw [h4, map_smul]
    have h5 := h.pr_pow j j l
    rw [ite_eq_left rfl] at h5
    rw [h5]
  · obtain ⟨q, hq⟩ := h.exists_aeval j y
    have h5 : ∀ l, ∃ c : ℂ, l < M → (S ^ l) (b j 0) = c • b j l := fun l => by
      by_cases hl : l < M
      · obtain ⟨c, -, h6⟩ := pow_chain h1 j l hl
        exact ⟨c, fun _ => h6⟩
      · exact ⟨0, fun h => absurd h hl⟩
    choose c hc' using h5
    refine ⟨fun l => q.coeff l * c l, ?_⟩
    rw [← hy, ← hq, aeval_eq_sum_of_pow h.pow, sum_apply]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [smul_apply, hc' l (Finset.mem_range.1 hl), smul_smul]

/-- The vectors of the block `i` of a level. -/
theorem block_eq_sum {I : Type} [Fintype I] [DecidableEq I] {w : I → E} (h : IsLevel S w M) {i : I} {x : E}
    (hx : h.pr i x = x) : ∃ a : ℕ → ℂ, x = ∑ l ∈ Finset.range M, a l • (S ^ l) (w i) := by
  obtain ⟨q, hq⟩ := h.exists_aeval i x
  refine ⟨q.coeff, ?_⟩
  rw [← hx, ← hq, aeval_eq_sum_of_pow h.pow, sum_apply]
  rfl

end Chains

section Split

variable {I : Type} [Fintype I] [DecidableEq I] {F E' : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']

/-- `r_{j,l} ↦ r_{j,l+1}` if `P j l`, and `0` otherwise. -/
noncomputable def shf {J : Type} [Fintype J] (r : J → ℕ → E') (M : ℕ) (P : J → ℕ → Prop) [∀ j l, Decidable (P j l)] :
    E' →L[ℂ] E' :=
  ∑ j, ∑ l ∈ Finset.range M, if P j l then (innerSL ℂ (r j l)).smulRight (r j (l + 1)) else 0

theorem shf_V {J : Type} [Fintype J] [DecidableEq J] {V : F →ₗᵢ[ℂ] E'} {r : J → ℕ → E'} {M : ℕ} (D : ExtData V r M)
    (P : J → ℕ → Prop) [∀ j l, Decidable (P j l)] (x : F) : shf r M P (V x) = 0 := by
  rw [shf, sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [sum_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  split_ifs
  · change inner ℂ (r j l) (V x) • r j (l + 1) = 0
    rw [D.perp', zero_smul]
  · rfl

theorem shf_r {J : Type} [Fintype J] [DecidableEq J] {V : F →ₗᵢ[ℂ] E'} {r : J → ℕ → E'} {M : ℕ} (D : ExtData V r M)
    (P : J → ℕ → Prop) [∀ j l, Decidable (P j l)] (j : J) {l : ℕ} (hl : l < M) :
    shf r M P (r j l) = if P j l then r j (l + 1) else 0 := by
  rw [shf, sum_apply, Finset.sum_eq_single j]
  · rw [sum_apply, Finset.sum_eq_single l]
    · split_ifs
      · change inner ℂ (r j l) (r j l) • r j (l + 1) = _
        rw [D.ortho j j l l hl hl, ite_eq_left ⟨rfl, rfl⟩, one_smul]
      · rfl
    · intro k hk hne
      split_ifs
      · change inner ℂ (r j k) (r j l) • r j (k + 1) = 0
        rw [D.ortho j j k l (Finset.mem_range.1 hk) hl, ite_eq_right (fun h => hne h.2), zero_smul]
      · rfl
    · intro h
      exact absurd (Finset.mem_range.2 hl) h
  · intro k _ hne
    rw [sum_apply]
    refine Finset.sum_eq_zero fun l' hl' => ?_
    split_ifs
    · change inner ℂ (r k l') (r j l) • r k (l' + 1) = 0
      rw [D.ortho k j l' l (Finset.mem_range.1 hl') hl, ite_eq_right (fun h => hne h.1), zero_smul]
    · rfl
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The vectors of the chains of the new level. -/
noncomputable def cv (V : F →ₗᵢ[ℂ] E') (r : Option I → ℕ → E') (W : F →L[ℂ] F) (w : I → F) (M m : ℕ) (s η : ℝ) :
    (I ⊕ I) ⊕ Unit → ℕ → E'
  | Sum.inl (Sum.inl i), l => V ((W ^ l) (w i))
  | Sum.inl (Sum.inr i), l =>
    if l < m then ((s : ℂ) ^ l)⁻¹ • V ((W ^ (M - m + l)) (w i)) + (η : ℂ) • r (some i) l else r (some i) l
  | Sum.inr _, l => r none l

/-- The vectors of the chains span `E'`. -/
theorem cv_span {M : ℕ} {W : F →L[ℂ] F} {w : I → F} (hW : IsLevel W w M) {V : F →ₗᵢ[ℂ] E'} {r : Option I → ℕ → E'}
    (D : ExtData V r M) (m : ℕ) (s : ℝ) {η : ℝ} (hηc : (η : ℂ) ≠ 0) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun q : ((I ⊕ I) ⊕ Unit) × Fin M => cv V r W w M m s η q.1 q.2) := by
  set Sp := Submodule.span ℂ (Set.range fun q : ((I ⊕ I) ⊕ Unit) × Fin M => cv V r W w M m s η q.1 q.2) with hSp
  have h0 : ∀ j l, l < M → cv V r W w M m s η j l ∈ Sp := fun j l hl => Submodule.subset_span ⟨(j, ⟨l, hl⟩), rfl⟩
  have hV : ∀ x, V x ∈ Sp := fun x => by
    rw [← hW.sum_pr_apply x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨a, ha⟩ := block_eq_sum hW (hW.pr_idem i x)
    rw [ha, map_sum]
    refine Submodule.sum_mem _ fun l hl => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (h0 (Sum.inl (Sum.inl i)) l (Finset.mem_range.1 hl))
  have hr : ∀ j l, l < M → r j l ∈ Sp := fun j l hl => by
    rcases j with _ | i
    · exact h0 (Sum.inr ()) l hl
    · have h1 := h0 (Sum.inl (Sum.inr i)) l hl
      change (if l < m then _ else _) ∈ Sp at h1
      by_cases h2 : l < m
      · rw [ite_eq_left h2] at h1
        have h3 := Sp.sub_mem h1 (Sp.smul_mem ((s : ℂ) ^ l)⁻¹ (hV ((W ^ (M - m + l)) (w i))))
        rw [add_sub_cancel_left] at h3
        exact (Sp.smul_mem_iff hηc).1 h3
      · rwa [ite_eq_right h2] at h1
  intro e _
  obtain ⟨x, c, rfl⟩ := D.span e
  exact Sp.add_mem (hV x) (Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun l hl =>
    Sp.smul_mem _ (hr j l (Finset.mem_range.1 hl)))

/-- The coordinates of the vectors `x` of the block `i` with `W^m x = 0`. -/
theorem exists_coeff {M m : ℕ} {W : F →L[ℂ] F} {w : I → F} (hW : IsLevel W w M) (hmM : m < M) :
    ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ i x, hW.pr i x = x → (W ^ m) x = 0 → ∃ a : ℕ → ℂ,
      x = ∑ l ∈ Finset.range m, a l • (W ^ (M - m + l)) (w i) ∧ ∀ l < m, ‖a l‖ ≤ c₁ * ‖x‖ := by
  let φ : I × Fin M → F →L[ℂ] ℂ := fun q => LinearMap.toContinuousLinearMap (hW.basis.coord q)
  have hφ : ∀ q q', φ q ((W ^ (q'.2 : ℕ)) (w q'.1)) = if q' = q then 1 else 0 := fun q q' => by
    change hW.basis.coord q ((W ^ (q'.2 : ℕ)) (w q'.1)) = _
    rw [← hW.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  refine ⟨∑ q, ‖φ q‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun i x hx hx0 => ?_⟩
  obtain ⟨u, hu⟩ := exists_of_pow_eq_zero hW hmM.le hx0
  have hu' : x = (W ^ (M - m)) (hW.pr i u) := by
    have h2 := DFunLike.congr_fun ((hW.pr_comm i).pow_left (M - m)).eq u
    change (W ^ (M - m)) (hW.pr i u) = hW.pr i ((W ^ (M - m)) u) at h2
    rw [h2, ← hu, hx]
  obtain ⟨a, ha⟩ := block_eq_sum hW (hW.pr_idem i u)
  have hx1 : x = ∑ l ∈ Finset.range m, a l • (W ^ (M - m + l)) (w i) := by
    rw [hu', ha, map_sum]
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono hmM.le) (fun l hl => ?_) fun l _ => ?_
    · have h3 : ¬ l < m := fun h => (Finset.mem_sdiff.1 hl).2 (Finset.mem_range.2 h)
      rw [map_smul, ← pow_add_apply, pow_apply_eq_zero hW.pow (by omega), smul_zero]
    · rw [map_smul, ← pow_add_apply]
  refine ⟨a, hx1, fun l hl => ?_⟩
  have hlt : ∀ k, k < m → M - m + k < M := fun k hk => by omega
  have h3 : φ (i, ⟨M - m + l, hlt l hl⟩) x = a l := by
    conv_lhs => rw [hx1]
    rw [map_sum, Finset.sum_eq_single l]
    · rw [map_smul, hφ (i, ⟨M - m + l, hlt l hl⟩) (i, ⟨M - m + l, hlt l hl⟩), ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro k hk hne
      have hk' := hlt k (Finset.mem_range.1 hk)
      have h4 : ((i, ⟨M - m + k, hk'⟩) : I × Fin M) ≠ (i, ⟨M - m + l, hlt l hl⟩) := fun e => by
        have h5 := Fin.ext_iff.1 (Prod.ext_iff.1 e).2
        dsimp only at h5
        omega
      rw [map_smul, hφ (i, ⟨M - m + l, hlt l hl⟩) (i, ⟨M - m + k, hk'⟩), ite_eq_right h4, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 hl) h
  rw [← h3]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.single_le_sum (f := fun q => ‖φ q‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)

/-- The pairs `(j, l)` for which the operator maps `r_{j,l}` to a multiple of `r_{j,l+1}`. -/
def pat (M m : ℕ) (j : Option I) (l : ℕ) : Prop := l + 1 < M ∧ ∀ i, j = some i → l + 1 ≠ m

theorem cv_card {M : ℕ} {W : F →L[ℂ] F} {w : I → F} (hW : IsLevel W w M) {V : F →ₗᵢ[ℂ] E'} {r : Option I → ℕ → E'}
    (D : ExtData V r M) : Fintype.card (((I ⊕ I) ⊕ Unit) × Fin M) = Module.finrank ℂ E' := by
  rw [D.finrank, hW.finrank, Fintype.card_prod, Fintype.card_sum, Fintype.card_sum, Fintype.card_option,
    Fintype.card_fin, Fintype.card_unit]
  ring

open Classical in
/-- The operator `W + s T₀ + ε G` and the first vectors of the chains form a level. -/
theorem split_level {M m : ℕ} {W : F →L[ℂ] F} {w : I → F} (hW : IsLevel W w M) {V : F →ₗᵢ[ℂ] E'}
    {r : Option I → ℕ → E'} (D : ExtData V r M) (hmM : m < M) {s η ε : ℝ} (hsc : (s : ℂ) ≠ 0) (hηc : (η : ℂ) ≠ 0)
    (hεc : (ε : ℂ) ≠ 0) {G S' : E' →L[ℂ] E'}
    (hSa : ∀ y, S' y = V (W (iadj V y)) + ((s : ℂ) • shf r M (pat (I := I) M m) y + (ε : ℂ) • G y))
    (hGb : ∀ j l, l < M → G (cv V r W w M m s η j l) = match j with
      | Sum.inl (Sum.inr i) => if l + 1 = m then r (some i) m else 0
      | _ => 0) (hnorm : ‖S'‖ < 1) :
    ∃ h : IsLevel S' (fun j => cv V r W w M m s η j 0) M,
      (∀ j l, l < M → h.pr j (cv V r W w M m s η j l) = cv V r W w M m s η j l) ∧
      ∀ j y, h.pr j y = y → ∃ a : ℕ → ℂ, y = ∑ l ∈ Finset.range M, a l • cv V r W w M m s η j l := by
  let b := cv V r W w M m s η
  let P := pat (I := I) M m
  have hWM : ∀ k ≥ M, ∀ x, (W ^ k) x = 0 := fun k hk x => pow_apply_eq_zero hW.pow hk x
  have hS1 : ∀ i l, l < M → S' (b (Sum.inl (Sum.inl i)) l) = V ((W ^ (l + 1)) (w i)) := fun i l hl => by
    rw [hSa, hGb _ l hl]
    change V (W (iadj V (V ((W ^ l) (w i))))) + ((s : ℂ) • shf r M P (V ((W ^ l) (w i))) + (ε : ℂ) • (0 : E')) = _
    rw [iadj_apply, shf_V D, smul_zero, smul_zero, add_zero, add_zero, pow_succ_apply]
  have hS2 : ∀ i l, l < M → S' (b (Sum.inl (Sum.inr i)) l) = if l + 1 = m then (ε : ℂ) • r (some i) m else
      if l + 1 < M then (s : ℂ) • b (Sum.inl (Sum.inr i)) (l + 1) else 0 := fun i l hl => by
    rw [hSa, hGb _ l hl]
    change V (W (iadj V (if l < m then _ else _))) + ((s : ℂ) • shf r M P (if l < m then _ else _) +
      (ε : ℂ) • if l + 1 = m then r (some i) m else 0) = _
    by_cases h1 : l < m
    · rw [ite_eq_left h1, map_add, map_smul, map_smul, D.iadj_r, smul_zero, add_zero, iadj_apply, map_smul, map_smul,
        map_add, map_smul, map_smul, shf_V D, smul_zero, zero_add, shf_r D P _ hl, ← pow_succ_apply]
      by_cases h2 : l + 1 = m
      · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right (fun h : P (some i) l => h.2 i rfl h2), smul_zero, smul_zero,
          zero_add, hWM _ (by omega), map_zero, smul_zero, zero_add]
      · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left (show l + 1 < M by omega),
          ite_eq_left (show P (some i) l from ⟨by omega, fun _ _ => h2⟩), smul_zero, add_zero]
        change _ = (s : ℂ) • (if l + 1 < m then _ else _)
        have h3 : (s : ℂ) * ((s : ℂ) ^ (l + 1))⁻¹ = ((s : ℂ) ^ l)⁻¹ := by
          rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hsc, one_mul]
        rw [ite_eq_left (show l + 1 < m by omega), smul_add, smul_smul (s : ℂ) ((s : ℂ) ^ (l + 1))⁻¹, h3]
        rfl
    · rw [ite_eq_right h1, D.iadj_r, map_zero, map_zero, zero_add, ite_eq_right (show l + 1 ≠ m by omega), smul_zero,
        add_zero, ite_eq_right (show l + 1 ≠ m by omega), shf_r D P _ hl]
      by_cases h2 : l + 1 < M
      · rw [ite_eq_left (show P (some i) l from ⟨h2, fun _ _ => by omega⟩), ite_eq_left h2]
        change _ = (s : ℂ) • (if l + 1 < m then _ else _)
        rw [ite_eq_right (show ¬ l + 1 < m by omega)]
      · rw [ite_eq_right (fun h : P (some i) l => h2 h.1), ite_eq_right h2, smul_zero]
  have hS3 : ∀ l, l < M → S' (b (Sum.inr ()) l) = if l + 1 < M then (s : ℂ) • b (Sum.inr ()) (l + 1) else 0 :=
      fun l hl => by
    rw [hSa, hGb _ l hl]
    change V (W (iadj V (r none l))) + ((s : ℂ) • shf r M P (r none l) + (ε : ℂ) • (0 : E')) = _
    rw [D.iadj_r, map_zero, map_zero, zero_add, smul_zero, add_zero, shf_r D P _ hl]
    by_cases h2 : l + 1 < M
    · rw [ite_eq_left (show P none l from ⟨h2, fun _ h => absurd h (by simp)⟩), ite_eq_left h2]
      rfl
    · rw [ite_eq_right (fun h : P none l => h2 h.1), ite_eq_right h2, smul_zero]
  exact isLevel_of_chains (S := S') (b := cv V r W w M m s η) hW.pos (fun j l hl => by
      rcases j with (i | i) | ⟨⟩
      · exact ⟨1, one_ne_zero, by rw [hS1 i l (by omega), one_smul]; rfl⟩
      · rw [hS2 i l (by omega)]
        by_cases h2 : l + 1 = m
        · refine ⟨ε, hεc, ?_⟩
          rw [ite_eq_left h2]
          change _ = (ε : ℂ) • (if l + 1 < m then _ else _)
          rw [ite_eq_right (show ¬ l + 1 < m by omega), h2]
        · exact ⟨s, hsc, by rw [ite_eq_right h2, ite_eq_left hl]⟩
      · exact ⟨s, hsc, by rw [hS3 l (by omega), ite_eq_left hl]⟩) (fun j l hl => by
      rcases j with (i | i) | ⟨⟩
      · rw [hS1 i l (by omega), hWM _ hl.ge, map_zero]
      · rw [hS2 i l (by omega), ite_eq_right (show l + 1 ≠ m by omega), ite_eq_right (show ¬ l + 1 < M by omega)]
      · rw [hS3 l (by omega), ite_eq_right (show ¬ l + 1 < M by omega)]) hnorm
    (by rw [← cv_card hW D, Fintype.card_prod, Fintype.card_fin]) (cv_span hW D m s hηc)

/-- The adjoint of `V` maps the vectors of the second copy of `i` into `Q_i`. -/
theorem iadj_cv {M m : ℕ} {W : F →L[ℂ] F} {w : I → F} (hW : IsLevel W w M) {V : F →ₗᵢ[ℂ] E'} {r : Option I → ℕ → E'}
    (D : ExtData V r M) (hmM : m < M) (s η : ℝ) (i : I) (l : ℕ) :
    hW.pr i (iadj V (cv V r W w M m s η (Sum.inl (Sum.inr i)) l)) =
        iadj V (cv V r W w M m s η (Sum.inl (Sum.inr i)) l) ∧
      (W ^ m) (iadj V (cv V r W w M m s η (Sum.inl (Sum.inr i)) l)) = 0 := by
  change hW.pr i (iadj V (if l < m then _ else _)) = iadj V (if l < m then _ else _) ∧
    (W ^ m) (iadj V (if l < m then _ else _)) = 0
  split_ifs with h2
  · rw [map_add, map_smul, map_smul, D.iadj_r, smul_zero, add_zero, iadj_apply]
    refine ⟨by rw [map_smul, hW.pr_pow, ite_eq_left rfl], ?_⟩
    rw [map_smul, ← pow_add_apply, pow_apply_eq_zero hW.pow (by omega), smul_zero]
  · rw [D.iadj_r, map_zero, map_zero]
    exact ⟨rfl, rfl⟩

/-- The distance of a vector of `Q_i` from the second copy of `i`. -/
theorem norm_sub_cv_le {M m : ℕ} {W : F →L[ℂ] F} {w : I → F} {V : F →ₗᵢ[ℂ] E'} {r : Option I → ℕ → E'}
    (D : ExtData V r M) (hmM : m < M) {s η c₁ : ℝ} (hs0 : 0 < s) (hη0 : 0 ≤ η) {i : I} {x : F} {a : ℕ → ℂ}
    (hx1 : x = ∑ l ∈ Finset.range m, a l • (W ^ (M - m + l)) (w i)) (hal : ∀ l < m, ‖a l‖ ≤ c₁ * ‖x‖) :
    ‖V x - ∑ l ∈ Finset.range m, (a l * (s : ℂ) ^ l) • cv V r W w M m s η (Sum.inl (Sum.inr i)) l‖ ≤
      c₁ * (∑ l ∈ Finset.range m, s ^ l) * η * ‖x‖ := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  have e : V x - ∑ l ∈ Finset.range m, (a l * (s : ℂ) ^ l) • cv V r W w M m s η (Sum.inl (Sum.inr i)) l =
      -∑ l ∈ Finset.range m, (a l * (s : ℂ) ^ l * η) • r (some i) l := by
    have h0 : V x = ∑ l ∈ Finset.range m, a l • V ((W ^ (M - m + l)) (w i)) := by
      conv_lhs => rw [hx1]
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
    rw [h0, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    change a l • V ((W ^ (M - m + l)) (w i)) - (a l * (s : ℂ) ^ l) • (if l < m then _ else _) = _
    rw [ite_eq_left (Finset.mem_range.1 hl), smul_add, smul_smul, smul_smul, mul_assoc (a l) ((s : ℂ) ^ l) _,
      mul_inv_cancel₀ (pow_ne_zero l hsc), mul_one, sub_add_cancel_left]
  rw [e, norm_neg, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  have hl' := Finset.mem_range.1 hl
  have h1 : 0 ≤ s ^ l := by positivity
  rw [norm_smul, D.norm_r _ (by omega), mul_one, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg hη0]
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hal l hl') h1) hη0
  linarith

theorem exists_small_smul (T : E' →L[ℂ] E') {t : ℝ} (ht : 0 < t) : ∃ s : ℝ, 0 < s ∧ ‖(s : ℂ) • T‖ < t := by
  refine ⟨t / (‖T‖ + 1), by positivity, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg T]

/-- The operator that links the two chains of the second copy of each `i`. -/
theorem exists_link_op {M : ℕ} {W : F →L[ℂ] F} {w : I → F} (hW : IsLevel W w M) {V : F →ₗᵢ[ℂ] E'}
    {r : Option I → ℕ → E'} (D : ExtData V r M) (m : ℕ) (s : ℝ) {η : ℝ} (hηc : (η : ℂ) ≠ 0) :
    ∃ G : E' →L[ℂ] E', ∀ j l, l < M → G (cv V r W w M m s η j l) = match j with
      | Sum.inl (Sum.inr i) => if l + 1 = m then r (some i) m else 0
      | _ => 0 := by
  let Bb := basisOfTopLeSpanOfCardEqFinrank (fun q : ((I ⊕ I) ⊕ Unit) × Fin M => cv V r W w M m s η q.1 q.2)
    (cv_span hW D m s hηc) (cv_card hW D)
  let g : ((I ⊕ I) ⊕ Unit) × Fin M → E' := fun q => match q.1 with
    | Sum.inl (Sum.inr i) => if (q.2 : ℕ) + 1 = m then r (some i) m else 0
    | _ => 0
  refine ⟨LinearMap.toContinuousLinearMap (Bb.constr ℂ g), fun j l hl => ?_⟩
  have h1 : Bb (j, ⟨l, hl⟩) = cv V r W w M m s η j l := by rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  have h2 := Bb.constr_basis ℂ g (j, ⟨l, hl⟩)
  rw [h1] at h2
  exact h2

open Classical in
/-- The operator of the splitting step, with the choice of the constants. -/
theorem exists_split_op {M m : ℕ} {W : F →L[ℂ] F} {w : I → F} (hW : IsLevel W w M) {V : F →ₗᵢ[ℂ] E'}
    {r : Option I → ℕ → E'} (D : ExtData V r M) (hmM : m < M) {θ ϱ c₁ : ℝ} (hθ : 0 < θ) (hϱ : 0 < ϱ) (hc₁0 : 0 ≤ c₁) :
    ∃ s η : ℝ, 0 < s ∧ 0 ≤ η ∧ c₁ * (∑ l ∈ Finset.range m, s ^ l) * η ≤ ϱ ∧
      ∃ (S' : E' →L[ℂ] E') (h : IsLevel S' (fun j => cv V r W w M m s η j 0) M), ‖S' - cj V W‖ < θ ∧
        (∀ j l, l < M → h.pr j (cv V r W w M m s η j l) = cv V r W w M m s η j l) ∧
        ∀ j y, h.pr j y = y → ∃ a : ℕ → ℂ, y = ∑ l ∈ Finset.range M, a l • cv V r W w M m s η j l := by
  have hθ'0 : 0 < min θ (1 - ‖W‖) := lt_min hθ (by linarith [hW.norm])
  obtain ⟨s, hs0, hsT⟩ := exists_small_smul (shf r M (pat (I := I) M m)) (half_pos hθ'0)
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ c₁ * (∑ l ∈ Finset.range m, s ^ l) * η ≤ ϱ := by
    have h1 : 0 ≤ c₁ * ∑ l ∈ Finset.range m, s ^ l :=
      mul_nonneg hc₁0 (Finset.sum_nonneg fun _ _ => pow_nonneg hs0.le _)
    generalize c₁ * ∑ l ∈ Finset.range m, s ^ l = c at h1 ⊢
    refine ⟨ϱ / (c + 1), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη0.ne'
  obtain ⟨G, hG⟩ := exists_link_op hW D m s hηc
  obtain ⟨ε, hε0, hεG⟩ := exists_small_smul G (half_pos hθ'0)
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0.ne'
  have hdist : ‖(s : ℂ) • shf r M (pat (I := I) M m) + (ε : ℂ) • G‖ < min θ (1 - ‖W‖) :=
    lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  have hnorm : ‖cj V W + ((s : ℂ) • shf r M (pat (I := I) M m) + (ε : ℂ) • G)‖ < 1 := by
    have h1 := norm_add_le (cj V W) ((s : ℂ) • shf r M (pat (I := I) M m) + (ε : ℂ) • G)
    have h2 := norm_cj_le V W
    have h3 := min_le_right θ (1 - ‖W‖)
    linarith
  obtain ⟨hL, hL1, hL2⟩ := split_level hW D hmM hsc hηc hεc (fun _ => rfl) hG hnorm
  refine ⟨s, η, hs0, hη0.le, hη, _, hL, ?_, hL1, hL2⟩
  rw [add_sub_cancel_left]
  exact lt_of_lt_of_le hdist (min_le_left _ _)

/-- **The splitting step.** -/
theorem split_step {M m : ℕ} {W : F →L[ℂ] F} {w : I → F} (hW : IsLevel W w M) (hmM : m < M) {θ ϱ : ℝ}
    (hθ : 0 < θ) (hϱ : 0 < ϱ) :
    ∃ (E' : Type) (_ : NormedAddCommGroup E') (_ : InnerProductSpace ℂ E') (_ : FiniteDimensional ℂ E')
      (V : F →ₗᵢ[ℂ] E') (S' : E' →L[ℂ] E') (w' : (I ⊕ I) ⊕ Unit → E') (hS : IsLevel S' w' M),
      ‖S' - cj V W‖ < θ ∧
      (∀ i x, hW.pr i x = x → hS.pr (Sum.inl (Sum.inl i)) (V x) = V x) ∧
      (∀ i y, hS.pr (Sum.inl (Sum.inl i)) y = y → ∃ x, hW.pr i x = x ∧ y = V x) ∧
      (∀ i y, hS.pr (Sum.inl (Sum.inr i)) y = y → hW.pr i (iadj V y) = iadj V y ∧ (W ^ m) (iadj V y) = 0) ∧
      (∀ i x, hW.pr i x = x → (W ^ m) x = 0 → ∃ y, hS.pr (Sum.inl (Sum.inr i)) y = y ∧ ‖V x - y‖ ≤ ϱ * ‖x‖) ∧
      ∀ y, hS.pr (Sum.inr ()) y = y → iadj V y = 0 := by
  classical
  obtain ⟨E', i1, i2, i3, V, r, D⟩ := exists_ext (I := Option I) F M
  have hM := hW.pos
  obtain ⟨c₁, hc₁0, hcoef⟩ := exists_coeff hW hmM
  obtain ⟨s, η, hs0, hη0, hsη, S', hL, hdist, hL1, hL2⟩ := exists_split_op hW D hmM hθ hϱ hc₁0
  refine ⟨E', i1, i2, i3, V, S', _, hL, hdist, fun i x hx => ?_, fun i y hy => ?_,
    fun i y hy => ?_, fun i x hx hx0 => ?_, fun y hy => ?_⟩
  · obtain ⟨a, ha⟩ := block_eq_sum hW hx
    rw [ha, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_smul, map_smul]
    exact congrArg (a l • ·) (hL1 (Sum.inl (Sum.inl i)) l (Finset.mem_range.1 hl))
  · obtain ⟨a, ha⟩ := hL2 _ y hy
    refine ⟨∑ l ∈ Finset.range M, a l • (W ^ l) (w i), ?_, ?_⟩
    · rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, hW.pr_pow, ite_eq_left rfl]
    · rw [ha, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul]
      rfl
  · obtain ⟨a, ha⟩ := hL2 _ y hy
    have h1 := iadj_cv hW D hmM s η i
    rw [ha, map_sum, map_sum, map_sum]
    refine ⟨Finset.sum_congr rfl fun l _ => ?_, Finset.sum_eq_zero fun l _ => ?_⟩
    · rw [map_smul, map_smul, (h1 l).1]
    · rw [map_smul, map_smul, (h1 l).2, smul_zero]
  · obtain ⟨a, hx1, hal⟩ := hcoef i x hx hx0
    refine ⟨∑ l ∈ Finset.range m, (a l * (s : ℂ) ^ l) • cv V r W w M m s η (Sum.inl (Sum.inr i)) l, ?_, ?_⟩
    · rw [map_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [map_smul, hL1 _ l (lt_trans (Finset.mem_range.1 hl) hmM)]
    · exact (norm_sub_cv_le D hmM hs0 hη0 hx1 hal).trans (mul_le_mul_of_nonneg_right hsη (norm_nonneg _))
  · obtain ⟨a, ha⟩ := hL2 _ y hy
    rw [ha, map_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [map_smul]
    change a l • iadj V (r none l) = 0
    rw [D.iadj_r, smul_zero]

end Split

end FinInv.ContLat
