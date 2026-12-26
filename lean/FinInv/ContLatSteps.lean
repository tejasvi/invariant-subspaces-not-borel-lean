import FinInv.ContLatSplitStep
import FinInv.ContLatGraph

/-!
# The graph step, the test step and the normal step for levels with labels

From every level `𝔏` there are the following steps (`FinInv/ContLatLevel.lean`). The index set does not change.
* `exists_graph`: a graph step for a relation `lab i ≤ sup {lab j : j ∈ J}`, with given errors `β` of `perp` and `ϱ` of
  the relation. The lower bounds are raised for `j ∈ J` only, by elements `a_j ≪ lab j` with `low i ≤ sup a_j`. The
  spaces and the operator are those of `column_step` (`FinInv/ContLatGraph.lean`).
* `exists_test`: a test step. The new space consists of the copies only, and the new operator is the operator `W` of
  `joining_high`. The lower bound is `ISP.Base41.detect`.
* `exists_normal`: a normal step for one point `ζ ∈ Σ`. Nilpotent operators close to diagonal operators with entries in
  `Σ` are added to the blocks (`Base0.append_step`, `Base0.exists_nil_near_diag`).

These are the steps of T. S. Tomar, "Continuous lattices of invariant subspaces", version 2, Subsections 4.2 to 4.4. The
paper credits the graph step and the test step to H. Liu and Q. Guo, and relations with an arbitrary finite set `J` to
H. Liu, Q. Guo and K. Deng. The normal step is taken there from "Operators with finitely many invariant subspaces" and
goes back to the draft "Spectra of transitive contractions and Halmos's third problem", which has no author's name.
-/

set_option linter.unusedSectionVars false

namespace FinInv.ContLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP.Base41

universe u

variable {L : Type u} [CompleteLattice L]

/-- A family that is orthonormal and completes the range of `V`, with entries `0`. -/
theorem exists_full_zero {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (V : F →ₗᵢ[ℂ] E) :
    ∃ (m : ℕ) (r : Fin m → E), Orthonormal ℂ r ∧ (∀ k, iadj V (r k) = 0) ∧ Full V r ∧ dgo r (fun _ => 0) = 0 := by
  have hr₀ : Orthonormal ℂ (Fin.elim0 : Fin 0 → E) := ⟨fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨m, r, hr, hrV, -, hfull, -⟩ := exists_full (V := V) hr₀ (fun k => k.elim0) (Fin.elim0 : Fin 0 → ℂ)
  refine ⟨m, fun k => r (Sum.inr k), hr.comp _ Sum.inr_injective, fun k => hrV _, fun x => ?_, ?_⟩
  · have h1 := hfull x
    rwa [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h1
  · refine ContinuousLinearMap.ext fun x => ?_
    rw [dgo_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [zero_mul, zero_smul]

/-- The orthogonality of `(u, 0, …, 0, u)` to the copies of a block. -/
theorem CLevel.Perp.inner_jc {𝔏 : CLevel L} {f : L} {u : 𝔏.lv.E} (hu : 𝔏.Perp f u) {N M : ℕ}
    {W : Cop 𝔏.lv.E (N + 1) →L[ℂ] Cop 𝔏.lv.E (N + 1)} {w : 𝔏.I → Cop 𝔏.lv.E (N + 1)} {hW : IsLevel W w M}
    (hpr : ∀ i, hW.pr i = pg 𝔏.lv.lev (N + 1) i) (i : 𝔏.I) (hi : 𝔏.low i ≤ f) (ξ : Cop 𝔏.lv.E (N + 1))
    (hξ : hW.pr i ξ = ξ) : inner ℂ ξ (jc N u) = 0 := by
  rw [hpr] at hξ
  exact inner_pg_jc 𝔏.lv.lev (fun g hg => hu g (bl_block hi hg)) hξ

open Classical in
/-- **The graph step.** -/
theorem exists_graph {B : Set L} (hB : IsWayBelowBasis B) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (h0S : (0 : ℂ) ∈ Sig)
    (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) (n : ℕ) (𝔏 : CLevel L) {lam β ϱ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hβ : 0 < β)
    (hϱ : 0 < ϱ) (i : 𝔏.I) (J : Finset 𝔏.I) (hJ0 : J.Nonempty) (hiJ : 𝔏.lab i ≤ J.sup 𝔏.lab) :
    ∃ (𝔏' : CLevel L) (lam' : ℝ) (K : CLink 𝔏 𝔏'), CStep Sig n 𝔏 lam β 𝔏' lam' K ∧ IsGraph ϱ 𝔏 𝔏' K i J := by
  obtain ⟨N, W, hW, hpr, -, h2d, -, -, θ, hθ, C, hC0, hlift⟩ := joining_high 𝔏.lv.lev hJ hS8 (δ := lam / 2)
    (ε := 1 / ((n : ℝ) + 2)) (by linarith) (by linarith) (by positivity)
  have hd := 𝔏.dim_ge
  obtain ⟨j₀, hj₀⟩ := hJ0
  obtain ⟨E', i1, i2, i3, V, S', w', hS, k0, k1, k2, k3⟩ :=
    column_step hW i (Finset.notMem_erase j₀ J) hθ hβ hϱ
  obtain ⟨a, ha1, ha2⟩ := wayBelow_finset_sup hB J 𝔏.lab ((𝔏.low_lt i).mono le_rfl hiJ)
  obtain ⟨m', r, hr, hrV, hfull, hdg⟩ := exists_full_zero V
  obtain ⟨b1, b2⟩ := hlift V hr hrV (fun _ => h0S) hS (by rw [hdg, add_zero]; exact k0)
  obtain ⟨lam', a1, a2, a3, a4, -⟩ := exists_lam n h0 hC0 hS.pos one_pos
  have hdM : 𝔏.lv.d < 2 * ((N + 2) * 𝔏.lv.d) := by nlinarith
  let 𝔏' : CLevel L :=
    { I := 𝔏.I
      lv := { E := E', S := S', v := w', d := 2 * ((N + 2) * 𝔏.lv.d), lev := hS }
      lab := 𝔏.lab
      low := fun j => 𝔏.low j ⊔ if j ∈ J then a j else ⊥
      lab_ne := 𝔏.lab_ne
      low_lt := fun j => (𝔏.low_lt j).sup (by
        split_ifs
        · exact (ha1 j).2
        · exact bot_wayBelow _)
      dim_ge := hd.trans hdM.le }
  let K : CLink 𝔏 𝔏' :=
    { inc := Function.Embedding.refl _, n := N, V := V, κ := Fin m', r := r, ν := fun _ => 0 }
  have hlow : ∀ j ∈ J, a j ≤ 𝔏'.low j := fun j hj => by
    change a j ≤ 𝔏.low j ⊔ if j ∈ J then a j else ⊥
    rw [ite_eq_left hj]
    exact le_sup_right
  refine ⟨𝔏', lam', K, ?_, Function.bijective_id, fun x hx => ?_⟩
  · refine
      { ortho := hr
        range := hrV
        full := hfull
        mem := fun _ => h0S
        near := b1
        lift := ⟨C, hC0, a4, b2 𝔏'.B (Nat.le_add_right _ _)⟩
        pos := a1
        half := a2
        small := a3
        dim := hdM
        lab_inc := fun _ => rfl
        low_inc := fun _ => le_sup_left
        block := fun j x hx => k1 j _ (by rw [hpr]; exact pg_jc 𝔏.lv.lev hx)
        perp := fun f u hu => ?_ }
    obtain ⟨u', h2, h3⟩ := k3 (fun j => 𝔏.low j ≤ f) (fun j => 𝔏'.low j ≤ f) (fun j hj => le_sup_left.trans hj)
      (fun h4 h5 => ha2.trans (Finset.sup_le fun j hj => (hlow j hj).trans (by
        by_cases h6 : j = j₀
        · rw [h6]
          exact h4
        · exact h5 j (Finset.mem_erase.2 ⟨h6, hj⟩)))) (jc N u) fun j hj ξ hξ => hu.inner_jc hpr j hj ξ hξ
    rw [norm_jc] at h3
    exact ⟨u', 𝔏'.perp_of_blocks h2, h3⟩
  · obtain ⟨g, h2, h3⟩ := k2 (jc N x) (by rw [hpr]; exact pg_jc 𝔏.lv.lev hx)
    rw [norm_jc, Finset.add_sum_erase _ _ hj₀] at h3
    exact ⟨g, fun j _ => h2 j, h3⟩

/-- **The test step.** -/
theorem exists_test {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) (n : ℕ) (𝔏 : CLevel L)
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ∃ (𝔏' : CLevel L) (lam' : ℝ) (K : CLink 𝔏 𝔏'), CStep Sig n 𝔏 lam 0 𝔏' lam' K ∧ IsTest n 𝔏 𝔏' lam' K := by
  obtain ⟨N, W, hW, hpr, htr, h2d, -, -, θ, hθ, C, hC0, hlift⟩ := joining_high 𝔏.lv.lev hJ hS8 (δ := lam / 2)
    (ε := 1 / ((n : ℝ) + 2)) (by linarith) (by linarith) (by positivity)
  have hd := 𝔏.dim_ge
  have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨ϖ, hϖ, hdet⟩ := detect 𝔏.lv.lev hW hpr htr hη
  obtain ⟨lam', a1, a2, a3, a4, a5⟩ := exists_lam n h0 hC0 hW.pos (ϖ := ϖ / (4 * ((n : ℝ) + 1))) (by positivity)
  have hdM : 𝔏.lv.d < (N + 2) * 𝔏.lv.d := by nlinarith
  let 𝔏' : CLevel L :=
    { I := 𝔏.I
      lv := { E := Cop 𝔏.lv.E (N + 1), S := W, v := fun i => emb 0 (𝔏.lv.v i), d := (N + 2) * 𝔏.lv.d, lev := hW }
      lab := 𝔏.lab, low := 𝔏.low, lab_ne := 𝔏.lab_ne, low_lt := 𝔏.low_lt, dim_ge := hd.trans hdM.le }
  let V : Cop 𝔏.lv.E (N + 1) →ₗᵢ[ℂ] 𝔏'.lv.E := LinearIsometry.id
  have hV : ∀ x, iadj V x = x := fun x => iadj_apply V x
  let r : Fin 0 → 𝔏'.lv.E := Fin.elim0
  let ν : Fin 0 → ℂ := Fin.elim0
  have hr : Orthonormal ℂ r := ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hdg : dgo r ν = 0 := by
    rw [dgo]
    exact Finset.sum_eq_zero fun k _ => k.elim0
  have hcj : cj V W = W := ContinuousLinearMap.ext fun x => cj_apply_map V W x
  obtain ⟨b1, b2⟩ := hlift V hr (fun k => k.elim0) (fun k : Fin 0 => (k.elim0 : ν k ∈ Sig)) hW
    (by rw [hcj, hdg, add_zero, sub_self, norm_zero]; exact hθ)
  let K : CLink 𝔏 𝔏' := { inc := Function.Embedding.refl _, n := N, V := V, κ := Fin 0, r := r, ν := ν }
  refine ⟨𝔏', lam', K, ?_, Function.bijective_id, ϖ, hϖ, a5, fun x y hx hy hxy => ?_⟩
  · refine
      { ortho := hr
        range := fun k => k.elim0
        full := fun x => ?_
        mem := fun k => k.elim0
        near := b1
        lift := ⟨C, hC0, a4, b2 𝔏'.B (Nat.le_add_right _ _)⟩
        pos := a1
        half := a2
        small := a3
        dim := hdM
        lab_inc := fun _ => rfl
        low_inc := fun _ => le_rfl
        block := fun j x hx => ?_
        perp := fun f u hu => ⟨K.J u, 𝔏'.perp_of_blocks fun j hj ξ hξ => hu.inner_jc hpr j hj ξ hξ,
          by rw [sub_self, norm_zero, zero_mul]⟩ }
    · change x = V (iadj V x) + ∑ k : Fin 0, inner ℂ (r k) x • r k
      rw [hV, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      rfl
    · change hW.pr j (jc N x) = jc N x
      rw [hpr]
      exact pg_jc 𝔏.lv.lev hx
  · refine hdet x y (by rwa [one_div_one_div]) (by rwa [one_div_one_div]) fun z z' hz hz' => hxy z z' ?_ ?_
    · rwa [lm_apply, hV]
    · rwa [lp'_apply, hV]

/-- **The normal step** for one point of `Σ`. -/
theorem exists_normal {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig) (h0S : (0 : ℂ) ∈ Sig)
    (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {ζ : ℂ} (hζ : ζ ∈ Sig) (n : ℕ) (𝔏 : CLevel L) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam ≤ 1) :
    ∃ (𝔏' : CLevel L) (lam' : ℝ) (K : CLink 𝔏 𝔏'), CStep Sig n 𝔏 lam 0 𝔏' lam' K ∧ IsNormal {ζ} 𝔏 𝔏' K := by
  obtain ⟨N, W, hW, hpr, -, h2d, -, -, θ, hθ, C, hC0, hlift⟩ := joining_high 𝔏.lv.lev hJ hS8 (δ := lam / 2)
    (ε := 1 / ((n : ℝ) + 2)) (by linarith) (by linarith) (by positivity)
  have hd := 𝔏.dim_ge
  have hWn : max ‖W‖ (1 / 8) < 1 := max_lt hW.norm (by norm_num)
  have hmin : 0 < min θ (1 - max ‖W‖ (1 / 8)) := lt_min hθ (by linarith)
  obtain ⟨ε₀, hε₀, hε₁⟩ := exists_small_mul (c := (Fintype.card 𝔏.I : ℝ)) (Nat.cast_nonneg _) (half_pos hmin)
  obtain ⟨m, hm, V₀, f, ν, i₀, hV₀, hv, hν, hνζ, hclose⟩ := exists_nil_near_diag hSc h0S hζ hε₀
  have hsmall : (Fintype.card 𝔏.I : ℝ) * ‖V₀ - dgo f ν‖ < min θ (1 - max ‖W‖ (1 / 8)) := by
    have h2 := mul_le_mul_of_nonneg_left hclose.le (Nat.cast_nonneg (α := ℝ) (Fintype.card 𝔏.I))
    linarith
  obtain ⟨E₂, j1, j2, j3, V, r₀, S₂, w₂, hL, hr₀, hr₀V, k0, k1, k2, -⟩ :=
    append_step hW (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := m)) hV₀ hv f.orthonormal (fun k => hS8 _ (hν k))
      (θ := θ) (lt_of_lt_of_le hsmall (min_le_left _ _)) (lt_of_lt_of_le hsmall (min_le_right _ _))
  obtain ⟨m', r, hr, hrV, -, hfull, hdg⟩ := exists_full hr₀ hr₀V fun q => ν q.2
  set ν' : (𝔏.I × Fin m) ⊕ Fin m' → ℂ := Sum.elim (fun q => ν q.2) fun _ => 0 with hν'
  have hν'S : ∀ k, ν' k ∈ Sig := by
    rintro (q | i)
    · exact hν q.2
    · exact h0S
  obtain ⟨b1, b2⟩ := hlift V hr hrV hν'S hL (by rw [hdg]; exact k0)
  obtain ⟨lam', a1, a2, a3, a4, -⟩ := exists_lam n h0 hC0 hL.pos one_pos
  have hdM : 𝔏.lv.d < (N + 2) * 𝔏.lv.d + m := by nlinarith
  let 𝔏' : CLevel L :=
    { I := 𝔏.I
      lv := { E := E₂, S := S₂, v := w₂, d := (N + 2) * 𝔏.lv.d + m, lev := hL }
      lab := 𝔏.lab, low := 𝔏.low, lab_ne := 𝔏.lab_ne, low_lt := 𝔏.low_lt, dim_ge := hd.trans hdM.le }
  let K : CLink 𝔏 𝔏' :=
    { inc := Function.Embedding.refl _, n := N, V := V, κ := (𝔏.I × Fin m) ⊕ Fin m', r := r, ν := ν' }
  refine ⟨𝔏', lam', K, ?_, Function.bijective_id, fun ξ hξ => ?_⟩
  · exact
      { ortho := hr
        range := hrV
        full := hfull
        mem := hν'S
        near := b1
        lift := ⟨C, hC0, a4, b2 𝔏'.B (Nat.le_add_right _ _)⟩
        pos := a1
        half := a2
        small := a3
        dim := hdM
        lab_inc := fun _ => rfl
        low_inc := fun _ => le_rfl
        block := fun j x hx => k1 j _ (by rw [hpr]; exact pg_jc 𝔏.lv.lev hx)
        perp := fun f u hu => ⟨K.J u, 𝔏'.perp_of_blocks fun j hj => k2 j _ fun ξ hξ => hu.inner_jc hpr j hj ξ hξ,
          by rw [sub_self, norm_zero, zero_mul]⟩ }
  · rw [Finset.mem_singleton.1 hξ]
    exact ⟨Sum.inl (Classical.arbitrary 𝔏.I, i₀), hνζ⟩

end FinInv.ContLat
