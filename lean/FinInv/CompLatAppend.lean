import FinInv.CompLatNormal

/-!
# The blocks of the new level

The space `F` for the blocks of the new level in Proposition 4.6 of T. S. Tomar, "Compact lattices of invariant
subspaces", version 3. It is the space of Lemma 4.5 (`Pre`), with two additions.

* `exists_append`: finitely many points of `Σ` are added as eigenvalues of a diagonal operator in the orthogonal
  complement (`append_step` in `FinInv/Base0D.lean`, `exists_nil_near_diag` in `FinInv/Base0C.lean`).
* `exists_small`: the polynomials are replaced by polynomials that are small on `Σ`. The proof is that of
  `joining_high` (`FinInv/ContLatLift.lean`).
* `Blk`, `exists_blk`: the result.

See the credits in `FinInv/SpecCompLatStep.lean`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 FinInv.ContLat ISP.Base41 Classical

section Append

theorem cj_dgo {F F' κ : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F'] [Fintype κ] (V : F →ₗᵢ[ℂ] F') (r : κ → F)
    (ν : κ → ℂ) : cj V (dgo r ν) = dgo (fun k => V (r k)) ν := ContinuousLinearMap.ext fun x => by
  rw [cj_apply, dgo_apply, dgo_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, inner_iadj]

theorem dgo_sumElim {F κ κ' : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype κ] [Fintype κ'] (r : κ → F)
    (r' : κ' → F) (ν : κ → ℂ) (ν' : κ' → ℂ) : dgo (Sum.elim r r') (Sum.elim ν ν') = dgo r ν + dgo r' ν' :=
  ContinuousLinearMap.ext fun x => by
    rw [_root_.add_apply, dgo_apply, dgo_apply, dgo_apply, Fintype.sum_sum_type]
    rfl

/-- **The diagonal part.** Finitely many points of `Σ` are added as eigenvalues. -/
theorem exists_append {Sig : Set ℂ} (hSc : IsConnected Sig) (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8)
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {W : F →L[ℂ] F} {w : Unit → F}
    {m : ℕ} (hW : IsLevel W w m) (l : List ℂ) : (∀ ξ ∈ l, ξ ∈ Sig) → ∀ θ : ℝ, 0 < θ →
    ∃ (F₂ : Type) (_ : NormedAddCommGroup F₂) (_ : InnerProductSpace ℂ F₂) (_ : FiniteDimensional ℂ F₂)
      (V : F →ₗᵢ[ℂ] F₂) (κ : Type) (_ : Fintype κ) (r : κ → F₂) (ν : κ → ℂ) (W₂ : F₂ →L[ℂ] F₂) (w₂ : Unit → F₂) (m₂ : ℕ)
      (_ : IsLevel W₂ w₂ m₂), Orthonormal ℂ r ∧ (∀ k, iadj V (r k) = 0) ∧ (∀ k, ν k ∈ Sig) ∧ (∀ ξ ∈ l, ∃ k, ν k = ξ) ∧
        ‖W₂ - (cj V W + dgo r ν)‖ < θ ∧ m ≤ m₂ ∧
        (l = [] → ∀ x, V (iadj V x) = x ∧ ∀ q : ℂ[X], aeval W₂ q x = V (aeval W q (iadj V x))) := by
  induction l with
  | nil =>
    intro _ θ hθ
    have hid : ∀ x : F, iadj (LinearIsometry.id : F →ₗᵢ[ℂ] F) x = x := fun x => iadj_apply LinearIsometry.id x
    refine ⟨F, inferInstance, inferInstance, inferInstance, LinearIsometry.id, Empty, inferInstance, fun k => k.elim,
      fun k => k.elim, W, w, m, hW, ⟨fun k => k.elim, fun k => k.elim⟩, fun k => k.elim, fun k => k.elim, ?_, ?_,
      le_rfl, fun _ x => ⟨hid x, fun q => by rw [hid]; rfl⟩⟩
    · exact fun ξ hξ => absurd hξ List.not_mem_nil
    · have h1 : W - (cj (LinearIsometry.id : F →ₗᵢ[ℂ] F) W + dgo (fun k : Empty => k.elim) fun k => k.elim) = 0 :=
        ContinuousLinearMap.ext fun x => by
          rw [_root_.sub_apply, _root_.add_apply, dgo_apply, Finset.univ_eq_empty,
            Finset.sum_empty, add_zero, cj_apply, hid]
          exact sub_self _
      rw [h1, norm_zero]
      exact hθ
  | cons ξ l ih =>
    intro hl θ hθ
    obtain ⟨F₂, _, _, _, V, κ, _, r, ν, W₂, w₂, m₂, hW₂, a1, a2, a3, a4, a5, a6, -⟩ :=
      ih (fun ξ hξ => hl ξ (List.mem_cons_of_mem _ hξ)) (θ / 2) (half_pos hθ)
    have hWn : max ‖W₂‖ (1 / 8) < 1 := max_lt hW₂.norm (by norm_num)
    have hε : 0 < min (θ / 2) (1 - max ‖W₂‖ (1 / 8)) := lt_min (half_pos hθ) (by linarith)
    obtain ⟨n, hn, V₀, f, μ, i₀, hV₀, hv, hμ, hμξ, hclose⟩ := exists_nil_near_diag hSc h0S (hl ξ List.mem_cons_self) hε
    have hone : (Fintype.card Unit : ℝ) * ‖V₀ - dgo f μ‖ < min (θ / 2) (1 - max ‖W₂‖ (1 / 8)) := by
      rw [Fintype.card_unit, Nat.cast_one, one_mul]
      exact hclose
    obtain ⟨F₃, _, _, _, V', r', W₃, w₃, hL, b1, b2, b3, -⟩ :=
      append_step hW₂ (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := n)) hV₀ hv f.orthonormal (fun k => hS8 _ (hμ k))
        (θ := θ / 2) (lt_of_lt_of_le hone (min_le_left _ _)) (lt_of_lt_of_le hone (min_le_right _ _))
    refine ⟨F₃, inferInstance, inferInstance, inferInstance, V'.comp V, κ ⊕ (Unit × Fin n), inferInstance,
      Sum.elim (fun k => V' (r k)) r', Sum.elim ν fun q => μ q.2, W₃, w₃, m₂ + n, hL, ?_, ?_, ?_, ?_, ?_, by omega,
      fun h => absurd h (List.cons_ne_nil _ _)⟩
    · refine ⟨?_, ?_⟩
      · rintro (k | q)
        · exact (V'.norm_map _).trans (a1.1 k)
        · exact b1.1 q
      · rintro (k | q) (k' | q') hne
        · change inner ℂ (V' (r k)) (V' (r k')) = 0
          rw [V'.inner_map_map]
          exact a1.2 fun h => hne (congrArg Sum.inl h)
        · change inner ℂ (V' (r k)) (r' q') = 0
          rw [← inner_iadj, b2, inner_zero_right]
        · change inner ℂ (r' q) (V' (r k')) = 0
          exact inner_V_r b2 q _
        · exact b1.2 fun h => hne (congrArg Sum.inr h)
    · rintro (k | q)
      · change iadj (V'.comp V) (V' (r k)) = 0
        rw [iadj_comp, iadj_apply, a2]
      · change iadj (V'.comp V) (r' q) = 0
        rw [iadj_comp, b2, map_zero]
    · rintro (k | q)
      · exact a3 k
      · exact hμ q.2
    · intro η hη
      rcases List.mem_cons.1 hη with rfl | hη
      · exact ⟨Sum.inr ((), i₀), hμξ⟩
      · obtain ⟨k, hk⟩ := a4 η hη
        exact ⟨Sum.inl k, hk⟩
    · have e1 : W₃ - (cj (V'.comp V) W + dgo (Sum.elim (fun k => V' (r k)) r') (Sum.elim ν fun q => μ q.2)) =
          (W₃ - (cj V' W₂ + dgo r' fun q => μ q.2)) + cj V' (W₂ - (cj V W + dgo r ν)) := by
        rw [dgo_sumElim, cj_sub, cj_add, cj_comp, cj_dgo]
        abel
      rw [e1]
      refine lt_of_le_of_lt (norm_add_le _ _) ?_
      have h1 := norm_cj_le V' (W₂ - (cj V W + dgo r ν))
      linarith

/-- **Polynomials that are small on `Σ`.** -/
theorem exists_small {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {W : F →L[ℂ] F} {w : Unit → F} {m : ℕ}
    (hW : IsLevel W w m) (hm : 2 ≤ m) {C₀ ε δ : ℝ} (hC₀ : 0 ≤ C₀) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {F₂ κ : Type} [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
      [FiniteDimensional ℂ F₂] [Fintype κ] {V : F →ₗᵢ[ℂ] F₂} {r : κ → F₂} {ν : κ → ℂ}, Orthonormal ℂ r →
      (∀ k, iadj V (r k) = 0) → (∀ k, ν k ∈ Sig) → ∀ {W₂ : F₂ →L[ℂ] F₂}, ‖W₂‖ ≤ 1 →
      ‖W₂ - (cj V W + dgo r ν)‖ ≤ θ → ∀ q₀ : ℂ[X], X ^ 2 ∣ q₀ → wt q₀ ≤ C₀ →
      ∃ q : ℂ[X], X ^ 2 ∣ q ∧ wt q ≤ C ∧ (∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) ∧
        ‖aeval W₂ q - cj V (aeval W q₀)‖ ≤ δ := by
  obtain ⟨C₁, hC₁, hh2⟩ := uniform_small hJ m hC₀ (lt_min hε (half_pos hδ))
  have hC0 : 0 < C₁ + 1 := by linarith
  refine ⟨δ / (2 * (C₁ + 1)), by positivity, C₁ + 1, hC0, ?_⟩
  intro F₂ κ _ _ _ _ V r ν hr hrV hν W₂ hW₂ hθ q₀ hq1 hq2
  have hq0 : q₀.coeff 0 = 0 := X_pow_dvd_iff.1 hq1 0 two_pos
  set p := cut m q₀ with hp
  have hp0 : p.coeff 0 = 0 := by rw [hp, coeff_cut, hq0, ite_self]
  have hpc : ∀ i, ‖p.coeff i‖ ≤ C₀ := fun i => by
    rw [hp, coeff_cut]
    split_ifs
    · exact (norm_coeff_le_wt hq0 i).trans hq2
    · rwa [norm_zero]
  have hpB : X ^ 2 ∣ p := X_pow_dvd_iff.2 fun k hk => by
    rw [hp, coeff_cut, X_pow_dvd_iff.1 hq1 k hk, ite_self]
  have hpm : ∀ i, m ≤ i → p.coeff i = 0 := fun i hi => by rw [hp, coeff_cut, ite_eq_right (by omega)]
  obtain ⟨q, hh1, -, g1, g2⟩ := hh2 p hp0 hpm hpc
  have hqB : X ^ 2 ∣ q := by
    have h9 : q = p + (q - p) := by ring
    rw [h9]
    exact dvd_add hpB ((pow_dvd_pow X hm).trans hh1)
  have hqc : q.coeff 0 = 0 := X_pow_dvd_iff.1 hqB 0 two_pos
  have hqW : aeval W q = aeval W q₀ := by
    have e1 : aeval W p = aeval W q₀ := by
      rw [aeval_eq_sum_of_pow hW.pow, aeval_eq_sum_of_pow hW.pow]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [hp, coeff_cut, ite_eq_left (Finset.mem_range.1 hl)]
    obtain ⟨g, hg⟩ := hh1
    have e2 : q = p + g * X ^ m := by linear_combination hg
    rw [e2, map_add, map_mul, map_pow, aeval_X, hW.pow, mul_zero, add_zero, e1]
  refine ⟨q, hqB, g1.trans (by linarith), fun z hz => (g2 z hz).trans (min_le_left _ _), ?_⟩
  set A₀ := cj V W + dgo r ν with hA₀
  have hA₀n : ‖A₀‖ ≤ 1 := norm_cj_add_dgo_le hr hrV zero_le_one hW.norm.le fun k => (hS8 _ (hν k)).trans (by norm_num)
  have hqA : aeval A₀ q - cj V (aeval W q₀) = dgo r fun k => q.eval (ν k) := by
    rw [hA₀, aeval_add_dgo hr (fun k => by rw [cj_apply, hrV k, map_zero, map_zero])
      (fun k x => by rw [cj_apply]; exact inner_V_r hrV k _) ν hqc, aeval_cj V W hqc, hqW, add_sub_cancel_left]
  have h1 : ‖aeval A₀ q - cj V (aeval W q₀)‖ ≤ δ / 2 := by
    rw [hqA]
    have h2 := norm_cj_add_dgo_le (V := V) hr hrV (A := 0) (ν := fun k => q.eval (ν k)) (c := δ / 2) (by linarith)
      (by rw [norm_zero]; linarith) fun k => (g2 _ (hν k)).trans (min_le_right _ _)
    rwa [cj_zero, zero_add] at h2
  have h2 : ‖aeval W₂ q - aeval A₀ q‖ ≤ δ / 2 := by
    refine (price hW₂ hA₀n q).trans ?_
    calc wt q * ‖W₂ - A₀‖ ≤ (C₁ + 1) * (δ / (2 * (C₁ + 1))) :=
          mul_le_mul (g1.trans (by linarith)) hθ (norm_nonneg _) hC0.le
      _ = δ / 2 := by field_simp
  refine (norm_sub_le_norm_sub_add_norm_sub _ (aeval A₀ q) _).trans ?_
  linarith

end Append

section Blk

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]

/-- The space for the blocks of the new level. -/
structure Blk (K : Type) [Fintype K] (z : D →L[ℂ] D) (c h θ ε : ℝ) (Sig : Set ℂ) (Xi : Finset ℂ) where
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
  /-- The index set of the eigenvalues. -/
  κ : Type
  [fκ : Fintype κ]
  /-- The eigenvectors. -/
  r : κ → F
  /-- The eigenvalues. -/
  ν : κ → ℂ
  ortho : Orthonormal ℂ r
  e_r : ∀ σ k, iadj (e σ) (r k) = 0
  mem : ∀ k, ν k ∈ Sig
  sub : ∀ ξ ∈ Xi, ∃ k, ν k = ξ
  near : ‖W - (∑ σ, cj (e σ) (bd fun _ => z) + Z₀ + dgo r ν)‖ ≤ θ
  lift : ∃ C : ℝ, 0 < C ∧ ∀ g : Bool → K → ℂ[X], (∀ σ k, g σ k ∈ Adm z c) →
    ∃ q : ℂ[X], X ^ 2 ∣ q ∧ wt q ≤ C ∧ (∀ x ∈ Sig, ‖q.eval x‖ ≤ ε) ∧
      ‖aeval W q - ∑ σ, cj (e σ) (bd fun k => aeval z (g σ k))‖ ≤ θ
  reach : Xi = ∅ → ∀ ξ y, iadj (e false) ξ ≠ 0 → ∃ q : ℂ[X], X ^ 2 ∣ q ∧ aeval W q ξ = e true y

attribute [instance] Blk.grp Blk.inn Blk.fin Blk.fκ

/-- **The space for the blocks of the new level.** -/
theorem exists_blk (K : Type) [Fintype K] {z : D →L[ℂ] D} {u : Unit → D} {d : ℕ} (hz : IsLevel z u d) {c h θ ε : ℝ}
    (hc : 0 ≤ c) (hh : ‖z‖ ≤ h) (hθ : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) {Sig : Set ℂ} (hJ : SmallPoly Sig 0)
    (hSc : IsConnected Sig) (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {Xi : Finset ℂ}
    (hXi : ∀ ξ ∈ Xi, ξ ∈ Sig) : Nonempty (Blk K z c h θ ε Sig Xi) := by
  obtain ⟨T⟩ := exists_pre K hz hc hh (ζ := θ / 4) (by linarith) (by linarith)
  obtain ⟨C₀, h1⟩ := T.lift
  have hd : 0 < d := hz.pos
  have hfd : Module.finrank ℂ D = d := by rw [hz.finrank, Fintype.card_unit, one_mul]
  have hm : 2 ≤ T.m := by
    have := T.dim
    omega
  obtain ⟨θ₁, hθ₁, C, hC, h2⟩ := exists_small hJ hS8 T.lev hm (C₀ := max C₀ 0) (le_max_right _ _) hε (half_pos hθ)
  obtain ⟨F₂, _, _, _, V, κ, _, r, ν, W₂, w₂, m₂, hW₂, a1, a2, a3, a4, a5, a6, a7⟩ :=
    exists_append hSc h0S hS8 T.lev Xi.toList (fun ξ hξ => hXi ξ (Finset.mem_toList.1 hξ)) (min (θ / 2) θ₁)
      (lt_min (half_pos hθ) hθ₁)
  have hcjs : ∀ G : Bool → (PiLp 2 fun _ : K => D) →L[ℂ] PiLp 2 fun _ : K => D,
      ∑ σ, cj (V.comp (T.e σ)) (G σ) = cj V (∑ σ, cj (T.e σ) (G σ)) := fun G => by
    rw [cj_sum]
    exact Finset.sum_congr rfl fun σ _ => cj_comp _ _ _
  refine ⟨{ F := F₂, W := W₂, w := w₂, m := m₂, lev := hW₂, dim := T.dim.trans a6, e := fun σ => V.comp (T.e σ),
            orth := fun x y => (V.inner_map_map _ _).trans (T.orth x y), Z₀ := cj V T.Z₀,
            norm_Z₀ := (norm_cj_le V _).trans T.norm_Z₀, Z₀_e := fun σ x => ?_, e_Z₀ := fun σ x => ?_, κ := κ, r := r,
            ν := ν, ortho := a1, e_r := fun σ k => by rw [iadj_comp, a2, map_zero], mem := a3,
            sub := fun ξ hξ => a4 ξ (Finset.mem_toList.2 hξ), near := ?_, lift := ⟨C, hC, fun g hg => ?_⟩,
            reach := fun hX ξ y hξ => ?_ }⟩
  · change cj V T.Z₀ (V (T.e σ x)) = 0
    rw [cj_apply_map, T.Z₀_e, map_zero]
  · rw [iadj_comp, cj_apply, iadj_apply, T.e_Z₀]
  · have e1 : W₂ - (∑ σ, cj (V.comp (T.e σ)) (bd fun _ => z) + cj V T.Z₀ + dgo r ν) =
        (W₂ - (cj V T.W + dgo r ν)) + cj V (T.W - (∑ σ, cj (T.e σ) (bd fun _ => z) + T.Z₀)) := by
      rw [hcjs, cj_sub, cj_add]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have h3 := (norm_cj_le V (T.W - (∑ σ, cj (T.e σ) (bd fun _ => z) + T.Z₀))).trans T.near
    have h4 := a5.le.trans (min_le_left _ _)
    linarith
  · obtain ⟨q₀, b1, b2, b3⟩ := h1 g hg
    obtain ⟨q, c1, c2, c3, c4⟩ := h2 a1 a2 a3 hW₂.norm.le (a5.le.trans (min_le_right _ _)) q₀ b1
      (b2.trans (le_max_left _ _))
    refine ⟨q, c1, c2, c3, ?_⟩
    rw [hcjs]
    have e1 : aeval W₂ q - cj V (∑ σ, cj (T.e σ) (bd fun k => aeval z (g σ k))) =
        (aeval W₂ q - cj V (aeval T.W q₀)) +
          cj V (aeval T.W q₀ - ∑ σ, cj (T.e σ) (bd fun k => aeval z (g σ k))) := by
      rw [cj_sub]
      abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have h3 := (norm_cj_le V (aeval T.W q₀ - ∑ σ, cj (T.e σ) (bd fun k => aeval z (g σ k)))).trans b3
    linarith
  · have h3 := a7 (by rw [hX, Finset.toList_empty])
    rw [iadj_comp] at hξ
    obtain ⟨q, c1, c2⟩ := T.reach _ y hξ
    refine ⟨q, c1, ?_⟩
    rw [(h3 ξ).2, c2]
    rfl

end Blk

end FinInv.CompLat
