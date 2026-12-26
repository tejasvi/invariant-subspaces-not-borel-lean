import FinInv.ContLatLevel
import FinInv.ContLatOrder
import FinInv.ContLatSplit

/-!
# The splitting step for levels with labels

* `exists_split`: from every level `𝔏` with labels in a lattice `L` with a basis `B` there is a splitting step
  (`CStep` with `β = 0` and `IsSplit`, `FinInv/ContLatLevel.lean`) with a given error `ϱ`, a given new label `c₀ ≠ 0`
  and a given finite set `F ⊂ L`.

The index set of the new level is `I ⊕ I ⊕ {*}`. For each `i` an element `c_i ∈ B` with `low i ≪ c_i ≪ lab i` and
`c_i ≠ 0` is chosen; it is the label of the second copy of `i`. The new lower bounds are
`low i ∨ c_i ∨ sup {b ∈ F : b ≪ lab i}` for the first copy, `low i` for the second copy, and `0` for `*`. The spaces and
the operator are those of `split_step` (`FinInv/ContLatSplit.lean`), applied to the operator `W` of `joining_high`, with
`m = d²`.

This follows T. S. Tomar, "Continuous lattices of invariant subspaces", version 2, Lemma 2.1 and Subsection 4.1.
-/

set_option linter.unusedSectionVars false

namespace FinInv.ContLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP.Base41

universe u

variable {L : Type u} [CompleteLattice L]

theorem norm_emb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ} (j : Fin (m + 1)) (x : E) :
    ‖(emb j x : Cop E m)‖ = ‖x‖ := by
  have h1 : ‖(emb j x : Cop E m)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [Cop.norm_sq, Finset.sum_eq_single j]
    · rw [emb_self]
    · intro k _ hk
      rw [emb_ne hk, norm_zero, zero_pow two_ne_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- Orthogonality to the blocks with `low i ≤ f` can be checked on each block. -/
theorem CLevel.perp_of_blocks (𝔏 : CLevel L) {f : L} {u : 𝔏.lv.E}
    (h : ∀ i, 𝔏.low i ≤ f → ∀ g, 𝔏.lv.lev.pr i g = g → inner ℂ g u = 0) : 𝔏.Perp f u := fun x hx => by
  rw [← 𝔏.lv.lev.sum_pr_apply x, sum_inner]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : 𝔏.low_le f i
  · exact h i hi _ (𝔏.lv.lev.pr_idem i x)
  · rw [hx i hi, inner_zero_left]

/-- A common choice of the next number `λ'`. -/
theorem exists_lam (n : ℕ) {lam C : ℝ} (h0 : 0 < lam) (hC : 0 < C) {d' : ℕ} (hd' : 0 < d') {ϖ : ℝ} (hϖ : 0 < ϖ) :
    ∃ lam' : ℝ, 0 < lam' ∧ lam' ≤ lam / 2 ∧ 2 * (d' : ℝ) * lam' ≤ (((n : ℝ) + 2) ^ d')⁻¹ ∧
      C * lam' ≤ 1 / ((n : ℝ) + 2) ∧ lam' ≤ ϖ := by
  have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hd'' : (0 : ℝ) < 2 * d' := by
    have : (0 : ℝ) < d' := by exact_mod_cast hd'
    linarith
  refine ⟨min (min (lam / 2) ϖ) (min ((((n : ℝ) + 2) ^ d')⁻¹ / (2 * d')) (1 / ((n : ℝ) + 2) / C)), ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_min (lt_min (by linarith) hϖ) (lt_min (by positivity) (by positivity))
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hd''.le).trans (le_of_eq ?_)
    exact mul_div_cancel₀ _ hd''.ne'
  · refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hC.le).trans (le_of_eq ?_)
    exact mul_div_cancel₀ _ hC.ne'
  · exact (min_le_left _ _).trans (min_le_right _ _)

open Classical in
/-- The lower bounds of the new level. -/
noncomputable def splitLow (𝔏 : CLevel L) (c : 𝔏.I → L) (F : Finset L) : (𝔏.I ⊕ 𝔏.I) ⊕ Unit → L :=
  Sum.elim (Sum.elim (fun i => (𝔏.low i ⊔ c i) ⊔ (F.filter fun b => WayBelow b (𝔏.lab i)).sup id) 𝔏.low) fun _ => ⊥

/-- **The splitting step.** -/
theorem exists_split {B : Set L} (hB : IsWayBelowBasis B) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (h0S : (0 : ℂ) ∈ Sig)
    (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) (n : ℕ) (𝔏 : CLevel L) {lam ϱ : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hϱ : 0 < ϱ)
    {c₀ : L} (hc₀ : c₀ ≠ ⊥) (F : Finset L) :
    ∃ (𝔏' : CLevel L) (lam' : ℝ) (K : CLink 𝔏 𝔏'), CStep Sig n 𝔏 lam 0 𝔏' lam' K ∧ IsSplit ϱ c₀ F 𝔏 𝔏' K := by
  classical
  obtain ⟨N, W, hW, hpr, -, h2d, hlast, hfirst, θ, hθ, C, hC0, hlift⟩ := joining_high 𝔏.lv.lev hJ hS8 (δ := lam / 2)
    (ε := 1 / ((n : ℝ) + 2)) (by linarith) (by linarith) (by positivity)
  have hd := 𝔏.dim_ge
  have hdM : 𝔏.lv.d ^ 2 < (N + 2) * 𝔏.lv.d := by nlinarith
  obtain ⟨E', i1, i2, i3, V, S', w', hS, k0, k1, k2, k3, k4, k5⟩ := split_step hW hdM hθ hϱ
  choose c hcB hc0 hc1 hc2 using fun i => exists_ne_bot_between hB (𝔏.lab_ne i) (𝔏.low_lt i)
  -- the completed orthonormal family, with entries `0`
  have hr₀ : Orthonormal ℂ (Fin.elim0 : Fin 0 → E') := ⟨fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨m', r, hr, hrV, -, hfull, hdg⟩ := exists_full (V := V) hr₀ (fun k => k.elim0) (Fin.elim0 : Fin 0 → ℂ)
  set ν : Fin 0 ⊕ Fin m' → ℂ := Sum.elim Fin.elim0 fun _ => 0 with hν
  have hνS : ∀ k, ν k ∈ Sig := by
    rintro (k | k)
    · exact k.elim0
    · exact h0S
  have hdg0 : dgo r ν = 0 := by
    rw [hdg, dgo]
    exact Finset.sum_eq_zero fun k _ => k.elim0
  obtain ⟨b1, b2⟩ := hlift V hr hrV hνS hS (by rw [hdg0, add_zero]; exact k0)
  obtain ⟨lam', a1, a2, a3, a4, -⟩ := exists_lam n h0 hC0 hS.pos one_pos
  have hcard : Fintype.card ((𝔏.I ⊕ 𝔏.I) ⊕ Unit) = 2 * Fintype.card 𝔏.I + 1 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit]
    ring
  let 𝔏' : CLevel L :=
    { I := (𝔏.I ⊕ 𝔏.I) ⊕ Unit
      lv := { E := E', S := S', v := w', d := (N + 2) * 𝔏.lv.d, lev := hS }
      lab := Sum.elim (Sum.elim 𝔏.lab c) fun _ => c₀
      low := splitLow 𝔏 c F
      lab_ne := by
        rintro ((i | i) | i)
        · exact 𝔏.lab_ne i
        · exact hc0 i
        · exact hc₀
      low_lt := by
        rintro ((i | i) | i)
        · exact ((𝔏.low_lt i).sup (hc2 i)).sup
            (finset_sup_wayBelow _ _ fun b hb => (Finset.mem_filter.1 hb).2)
        · exact hc1 i
        · exact bot_wayBelow _
      dim_ge := by
        rw [hcard]
        change _ ≤ (N + 2) * 𝔏.lv.d
        nlinarith }
  let K : CLink 𝔏 𝔏' :=
    { inc := ⟨fun i => Sum.inl (Sum.inl i), fun i j h => Sum.inl_injective (Sum.inl_injective h)⟩
      n := N, V := V, κ := Fin 0 ⊕ Fin m', r := r, ν := ν }
  have hB' : 𝔏'.B ≤ Fintype.card (𝔏.I × Bool) + (𝔏.lv.d - 1) := by
    change Fintype.card (((𝔏.I ⊕ 𝔏.I) ⊕ Unit) × Bool) ≤ _
    rw [Fintype.card_prod, hcard, Fintype.card_prod, Fintype.card_bool]
    omega
  refine ⟨𝔏', lam', K, ?_, ⟨fun i => Sum.inl (Sum.inr i), fun i => ⟨hc2 i, le_rfl, ?_, fun x hx => ?_⟩⟩,
    fun P z hz => ?_, ⟨Sum.inr (), rfl⟩, fun i b hb hbi => ?_⟩
  · refine
      { ortho := hr
        range := hrV
        full := hfull
        mem := hνS
        near := b1
        lift := ⟨C, hC0, a4, b2 𝔏'.B hB'⟩
        pos := a1
        half := a2
        small := a3
        dim := ?_
        lab_inc := fun _ => rfl
        low_inc := fun i => le_sup_left.trans le_sup_left
        block := fun i x hx => k1 i _ (by rw [hpr]; exact pg_jc 𝔏.lv.lev hx)
        perp := fun f u hu => ⟨K.J u, ?_, by rw [sub_self, norm_zero, zero_mul]⟩ }
    · change 𝔏.lv.d < (N + 2) * 𝔏.lv.d
      nlinarith
    · -- orthogonality is preserved exactly
      have hu' : ∀ i, 𝔏.low i ≤ f → ∀ ξ : Cop 𝔏.lv.E (N + 1), hW.pr i ξ = ξ → inner ℂ ξ (jc N u) = 0 :=
        fun i hi ξ hξ => by
          rw [hpr] at hξ
          exact inner_pg_jc 𝔏.lv.lev (fun g hg => hu g (bl_block hi hg)) hξ
      refine 𝔏'.perp_of_blocks ?_
      have hV : ∀ g : E', inner ℂ g (V (jc N u)) = inner ℂ (iadj V g) (jc N u) := fun g => by
        rw [← inner_conj_symm, ← inner_iadj, inner_conj_symm]
      rintro ((i | i) | i) hi g hg
      · obtain ⟨ξ, hξ, rfl⟩ := k2 i g hg
        change inner ℂ (V ξ) (V (jc N u)) = 0
        rw [V.inner_map_map]
        exact hu' i ((le_sup_left.trans le_sup_left).trans hi) ξ hξ
      · change inner ℂ g (V (jc N u)) = 0
        rw [hV]
        exact hu' i hi _ (k3 i g hg).1
      · change inner ℂ g (V (jc N u)) = 0
        rw [hV, k5 g hg, inner_zero_left]
  · exact le_sup_right.trans le_sup_left
  · obtain ⟨y, hy1, hy2⟩ := k4 i (emb (Fin.last (N + 1)) x) (by rw [hpr, pg_emb, hx]) (hlast x)
    rw [norm_emb] at hy2
    exact ⟨y, hy1, hy2⟩
  · -- the first components
    let ψ : E' →L[ℂ] 𝔏.lv.E := prj 𝔏.lv.E 0 ∘L iadj V
    have key : ∀ j, P j → ∀ g, hS.pr j g = g → iadj V g 0 ∈ bl 𝔏.lv.lev fun i => P (K.inc i) := by
      rintro ((i | i) | i) hi g hg
      · obtain ⟨ξ, hξ, rfl⟩ := k2 i g hg
        rw [iadj_apply]
        rw [hpr] at hξ
        exact bl_block (P := fun i => P (K.inc i)) hi (congrArg (fun x : Cop 𝔏.lv.E (N + 1) => x 0) hξ)
      · rw [hfirst _ (k3 i g hg).2]
        exact Submodule.zero_mem _
      · rw [k5 g hg]
        exact Submodule.zero_mem _
    exact bl_induction (h := hS) (M := (bl 𝔏.lv.lev fun i => P (K.inc i)).comap (ψ : E' →ₗ[ℂ] 𝔏.lv.E))
      (fun j hj g hg => key j hj g hg) hz
  · exact (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hb, hbi⟩)).trans le_sup_right

end FinInv.ContLat
