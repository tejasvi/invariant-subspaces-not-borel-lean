import FinInv.Q81Step
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Arrays and the change of labels

Section 3 of T. S. Tomar, "Compact lattices of invariant subspaces", version 3. `P` and `P'` are finite lattices.

* `Om P` is the set `Ω(P)` of the pairs `(i, j)` with `i ≰ j`. A level over `P` is a level (`IsLevel`) whose blocks
  have these indices. For a sign `s` let `Sel s a (i, j)` be `i ≤ a` for `s = -` (`false`) and `a ≰ j` for `s = +`
  (`true`). The sum of the blocks with `Sel false a` is the lower space of `a`, that of the blocks with `Sel true a`
  the upper space.
* `IsLevel.toD`, `IsLevel.ofD`: every block of a level is identified with a fixed space `D` with a cyclic nilpotent
  operator `z`, a level with one block.
* `Arr`: the array of **Lemma 3.1** for `E^A` and increasing maps `φ_α : P' → P`. It is given in coordinates. `K` is the
  set of the copies of `D`; the copy `k` has a type `ty k ∈ A × Ω(P)`, a row and a column in `P'` with `row k ≰ col k`.
  `Φ` maps the orthogonal sum `D^K` onto the Hilbert space `Y`, the orthogonal sum of `E^A` and of further copies of
  `D`. So the block `(i, j)` of `Y` is the image of the copies with row `i` and column `j`, and the projections of the
  paper onto rows and columns are, in these coordinates, the projections onto sets of copies. `act_fst`, `act_snd`: `Φ`
  respects the action of families of polynomials that depend on the type. `lower`, `upper`: part (a) of the lemma.
* `exists_arr` (`FinInv/CompLatLabels.lean`): **Lemma 3.1**. In the notation of the paper, the coordinate of a vector
  `v` at the copy `(τ, a, b)` is its coefficient at `y_{ab}(x)`, and `vv` computes from these coefficients the
  components of `v` at the copies `[x]_{ab}`. Here the types `τ = (α, p)` contain the block `p` itself, not only its
  row or column.

See the credits in `FinInv/SpecCompLatStep.lean`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Q81 ISP.Base41

section Labels

variable {P : Type} [Lattice P] [BoundedOrder P]

/-- The set `Ω(P)`. -/
abbrev Om (P : Type) [Lattice P] : Type := {p : P × P // ¬ p.1 ≤ p.2}

noncomputable instance [Fintype P] : Fintype (Om P) := by
  classical
  exact inferInstance

noncomputable instance : DecidableEq (Om P) := Classical.decEq _

/-- The blocks of the lower space (`s = false`) and of the upper space (`s = true`) of `a`. -/
def Sel (s : Bool) (a : P) (p : Om P) : Prop := if s then ¬ a ≤ p.1.2 else p.1.1 ≤ a

theorem Sel.mono {s : Bool} {a b : P} {p : Om P} (h : Sel s a p) (hab : a ≤ b) : Sel s b p := by
  cases s
  · exact le_trans (show p.1.1 ≤ a from h) hab
  · exact fun h1 => (show ¬ a ≤ p.1.2 from h) (hab.trans h1)

theorem sel_top (s : Bool) (p : Om P) : Sel s ⊤ p := by
  cases s
  · exact le_top
  · exact fun h => p.2 (le_top.trans h)

theorem not_sel_bot (s : Bool) (p : Om P) : ¬ Sel s ⊥ p := by
  cases s
  · exact fun h => p.2 (le_trans h bot_le)
  · exact fun h => h bot_le

end Labels

/-! ### The identification of the blocks -/

section Blocks

variable {I : Type} [Fintype I] [DecidableEq I] {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
  {S : E →L[ℂ] E} {v : I → E} {d : ℕ} (h : IsLevel S v d) {z : D →L[ℂ] D} {u : Unit → D} (hz : IsLevel z u d)

/-- The map `z^l u ↦ S^l v_i` of `D` onto the block `i`. -/
noncomputable def ofD (i : I) : D →L[ℂ] E :=
  LinearMap.toContinuousLinearMap (hz.basis.constr ℂ fun q => (S ^ (q.2 : ℕ)) (v i))

/-- The map of `E` onto `D` that is `0` on the blocks `j ≠ i` and maps `S^l v_i` to `z^l u`. -/
noncomputable def toD (i : I) : E →L[ℂ] D :=
  LinearMap.toContinuousLinearMap (h.basis.constr ℂ fun q => if q.1 = i then (z ^ (q.2 : ℕ)) (u ()) else 0)

include h hz

theorem ofD_pow (i : I) {l : ℕ} (hl : l < d) : ofD (S := S) (v := v) hz i ((z ^ l) (u ())) = (S ^ l) (v i) := by
  have h1 := hz.basis.constr_basis ℂ (fun q : Unit × Fin d => (S ^ (q.2 : ℕ)) (v i)) ((), ⟨l, hl⟩)
  rw [hz.basis_apply] at h1
  exact h1

theorem toD_pow (i j : I) {l : ℕ} (hl : l < d) :
    toD (z := z) (u := u) h i ((S ^ l) (v j)) = if j = i then (z ^ l) (u ()) else 0 := by
  have h1 := h.basis.constr_basis ℂ (fun q : I × Fin d => if q.1 = i then (z ^ (q.2 : ℕ)) (u ()) else 0) (j, ⟨l, hl⟩)
  rw [h.basis_apply] at h1
  exact h1

theorem ofD_toD (i : I) (x : E) : ofD (S := S) (v := v) hz i (toD (z := z) (u := u) h i x) = h.pr i x := by
  have h1 : ofD (S := S) (v := v) hz i ∘L toD (z := z) (u := u) h i = h.pr i := h.hom_ext fun j l hl => by
    change ofD hz i (toD h i _) = _
    rw [toD_pow h hz i j hl, h.pr_pow]
    split_ifs with hj
    · rw [ofD_pow h hz i hl, hj]
    · exact map_zero _
  exact DFunLike.congr_fun h1 x

theorem toD_ofD (i : I) (x : D) : toD (z := z) (u := u) h i (ofD (S := S) (v := v) hz i x) = x := by
  have h1 : toD (z := z) (u := u) h i ∘L ofD (S := S) (v := v) hz i = ContinuousLinearMap.id ℂ D :=
    hz.hom_ext fun j l hl => by
      change toD h i (ofD hz i ((z ^ l) (u ()))) = (z ^ l) (u ())
      rw [ofD_pow h hz i hl, toD_pow h hz i i hl, ite_eq_left rfl]
  exact DFunLike.congr_fun h1 x

theorem pr_ofD (i j : I) (x : D) :
    h.pr j (ofD (S := S) (v := v) hz i x) = if i = j then ofD (S := S) (v := v) hz i x else 0 := by
  have h1 := ofD_toD h hz i (ofD (S := S) (v := v) hz i x)
  rw [toD_ofD h hz] at h1
  by_cases hij : i = j
  · rw [ite_eq_left hij, ← hij, ← h1]
  · rw [ite_eq_right hij, h1, h.pr_ne fun h2 => hij h2.symm]

theorem ofD_aeval (i : I) (q : ℂ[X]) (x : D) :
    ofD (S := S) (v := v) hz i (aeval z q x) = aeval S q (ofD (S := S) (v := v) hz i x) := by
  have h1 : ofD (S := S) (v := v) hz i ∘L z = S ∘L ofD (S := S) (v := v) hz i := by
    refine hz.hom_ext fun _ l hl => ?_
    have e1 := ofD_pow h hz i hl
    have e2 : ofD (S := S) (v := v) hz i ((z ^ (l + 1)) (u ())) = (S ^ (l + 1)) (v i) := by
      by_cases hl' : l + 1 < d
      · exact ofD_pow h hz i hl'
      · rw [pow_apply_eq_zero hz.pow (not_lt.1 hl'), pow_apply_eq_zero h.pow (not_lt.1 hl'), map_zero]
    rw [pow_succ_apply, pow_succ_apply, ← e1] at e2
    exact e2
  have h2 : ∀ (n : ℕ) (x : D), ofD (S := S) (v := v) hz i ((z ^ n) x) = (S ^ n) (ofD (S := S) (v := v) hz i x) := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro x
      rw [pow_succ_apply, pow_succ_apply, ← ih]
      exact DFunLike.congr_fun h1 _
  rw [aeval_eq_sum_range, aeval_eq_sum_range, sum_apply, sum_apply, map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [smul_apply, smul_apply, map_smul, h2]

end Blocks

/-! ### Arrays -/

section Arrays

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup D]
  [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ}

/-- The orthogonal projection of `x` onto the lower or upper space of `a`. -/
noncomputable def selProj (h : IsLevel S v d) (s : Bool) (a : P) : E →L[ℂ] E := (bl h (Sel s a)).starProjection

/-- The Hilbert space of an array: the orthogonal sum of `E^A` and of copies of `D`. -/
abbrev YSp (A E K₀ D : Type) [Fintype A] [Fintype K₀] [NormedAddCommGroup E] [NormedAddCommGroup D] : Type :=
  WithLp 2 (PiLp 2 (fun _ : A => E) × PiLp 2 (fun _ : K₀ => D))

/-- The array of Lemma 3.1. -/
structure Arr (h : IsLevel S v d) (z : D →L[ℂ] D) (φ : A → P' →o P) (s : Bool) (ϱ : ℝ) where
  /-- The copies of `D`. -/
  K : Type
  [fK : Fintype K]
  /-- The types. -/
  ty : K → A × Om P
  /-- The rows. -/
  row : K → P'
  /-- The columns. -/
  col : K → P'
  not_le : ∀ k, ¬ row k ≤ col k
  /-- The copies in the orthogonal complement of `E^A`. -/
  K₀ : Type
  [fK₀ : Fintype K₀]
  /-- The types. -/
  ty₀ : K₀ → A × Om P
  /-- The coordinates. -/
  Φ : PiLp 2 (fun _ : K => D) ≃L[ℂ] YSp A E K₀ D
  act_fst : ∀ (g : A × Om P → ℂ[X]) (x : PiLp 2 fun _ : K => D) (α : A),
    (Φ (WithLp.toLp 2 fun k => aeval z (g (ty k)) (x k))).fst α =
      ∑ p, aeval S (g (α, p)) (h.pr p ((Φ x).fst α))
  act_snd : ∀ (g : A × Om P → ℂ[X]) (x : PiLp 2 fun _ : K => D) (k : K₀),
    (Φ (WithLp.toLp 2 fun k => aeval z (g (ty k)) (x k))).snd k = aeval z (g (ty₀ k)) ((Φ x).snd k)
  lower : ∀ (y : PiLp 2 fun _ : A => E) (L : P'), ∃ x : PiLp 2 fun _ : K => D, (∀ k, ¬ row k ≤ L → x k = 0) ∧
    ‖Φ x - WithLp.toLp 2 (WithLp.toLp 2 fun α => selProj h s (φ α L) (y α), 0)‖ ≤ ϱ * ‖y‖
  upper : ∀ (y : PiLp 2 fun _ : A => E) (L : P'), ∃ w : YSp A E K₀ D,
    (∀ x : PiLp 2 fun _ : K => D, (∀ k, L ≤ col k → x k = 0) → inner ℂ w (Φ x) = 0) ∧
    ‖w - WithLp.toLp 2 (WithLp.toLp 2 fun α => y α - selProj h s (φ α L) (y α), 0)‖ ≤ ϱ * ‖y‖

attribute [instance] Arr.fK Arr.fK₀

end Arrays

/-! ### The construction -/

section Construction

open Classical

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup D]
  [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] (φ : A → P' →o P) (s : Bool)

/-- The copies `(τ, a, b)`: `φ_α(a)` selects the block of `τ`, and `φ_α(b)` does not. -/
abbrev Cpy : Type := {k : (A × Om P) × P' × P' // Sel s (φ k.1.1 k.2.1) k.1.2 ∧ ¬ Sel s (φ k.1.1 k.2.2) k.1.2}

/-- The copies that do not belong to `E^A`. -/
abbrev Cpy₀ : Type := {k : Cpy φ s // ¬ (k.1.2.1 = ⊤ ∧ k.1.2.2 = ⊥)}

variable (hb : ∀ α, φ α ⊥ = ⊥) (ht : ∀ α, φ α ⊤ = ⊤)

/-- The copy of `E^A` of the type `τ`. -/
def org (τ : A × Om P) : Cpy φ s := ⟨(τ, ⊤, ⊥), by
  rw [ht, hb]
  exact ⟨sel_top s _, not_sel_bot s _⟩⟩

/-- The copy with the same type and the same row, and with the column `⊥`. -/
def botCol (k : Cpy φ s) : Cpy φ s := ⟨(k.1.1, k.1.2.1, ⊥), k.2.1, by
  rw [hb]
  exact not_sel_bot s _⟩

/-- The sum of the coordinates of a type `τ` in the column `b`. -/
noncomputable def colSum (τ : A × Om P) (b : P') : (Cpy φ s → D) →ₗ[ℂ] D :=
  ∑ k : Cpy φ s, if k.1.1 = τ ∧ k.1.2.2 = b then (LinearMap.proj k : (Cpy φ s → D) →ₗ[ℂ] D) else 0

/-- The component at the copy `[x]_{ab}` of the vector with given coefficients at the vectors `y_{ab}(x)`. -/
noncomputable def vv (t : ℝ) (k : Cpy φ s) : (Cpy φ s → D) →ₗ[ℂ] D :=
  if k.1.2.1 = ⊤ then
    if k.1.2.2 = ⊥ then colSum φ s k.1.1 ⊥ else ((t : ℂ)⁻¹) • (colSum φ s k.1.1 k.1.2.2 - colSum φ s k.1.1 ⊥)
  else if k.1.2.2 = ⊥ then (t : ℂ) • (LinearMap.proj k : (Cpy φ s → D) →ₗ[ℂ] D)
  else (LinearMap.proj k : (Cpy φ s → D) →ₗ[ℂ] D) - LinearMap.proj (botCol φ s hb k)

variable {φ s}

theorem colSum_apply (τ : A × Om P) (b : P') (x : Cpy φ s → D) :
    colSum φ s τ b x = ∑ k : Cpy φ s, if k.1.1 = τ ∧ k.1.2.2 = b then x k else 0 := by
  unfold colSum
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> rfl

theorem vv_top_bot {t : ℝ} {k : Cpy φ s} (h1 : k.1.2.1 = ⊤) (h2 : k.1.2.2 = ⊥) (x : Cpy φ s → D) :
    vv φ s hb t k x = colSum φ s k.1.1 ⊥ x := by
  rw [vv, ite_eq_left h1, ite_eq_left h2]

theorem vv_top {t : ℝ} {k : Cpy φ s} (h1 : k.1.2.1 = ⊤) (h2 : k.1.2.2 ≠ ⊥) (x : Cpy φ s → D) :
    vv φ s hb t k x = ((t : ℂ)⁻¹) • (colSum φ s k.1.1 k.1.2.2 x - colSum φ s k.1.1 ⊥ x) := by
  rw [vv, ite_eq_left h1, ite_eq_right h2]
  rfl

theorem vv_bot {t : ℝ} {k : Cpy φ s} (h1 : k.1.2.1 ≠ ⊤) (h2 : k.1.2.2 = ⊥) (x : Cpy φ s → D) :
    vv φ s hb t k x = (t : ℂ) • x k := by
  rw [vv, ite_eq_right h1, ite_eq_left h2]
  rfl

theorem vv_else {t : ℝ} {k : Cpy φ s} (h1 : k.1.2.1 ≠ ⊤) (h2 : k.1.2.2 ≠ ⊥) (x : Cpy φ s → D) :
    vv φ s hb t k x = x k - x (botCol φ s hb k) := by
  rw [vv, ite_eq_right h1, ite_eq_right h2]
  rfl

/-- `vv` respects operators that depend only on the type. -/
theorem vv_act {t : ℝ} (G : A × Om P → D →L[ℂ] D) (x : Cpy φ s → D) (k : Cpy φ s) :
    vv φ s hb t k (fun k => G k.1.1 (x k)) = G k.1.1 (vv φ s hb t k x) := by
  have h1 : ∀ τ b, colSum φ s τ b (fun k => G k.1.1 (x k)) = G τ (colSum φ s τ b x) := fun τ b => by
    rw [colSum_apply, colSum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [h.1]
    · rw [map_zero]
  by_cases hr : k.1.2.1 = ⊤
  · by_cases hc : k.1.2.2 = ⊥
    · rw [vv_top_bot hb hr hc, vv_top_bot hb hr hc, h1]
    · rw [vv_top hb hr hc, vv_top hb hr hc, h1, h1, map_smul, map_sub]
  · by_cases hc : k.1.2.2 = ⊥
    · rw [vv_bot hb hr hc, vv_bot hb hr hc, map_smul]
    · rw [vv_else hb hr hc, vv_else hb hr hc, map_sub]
      rfl

/-- If the coordinates vanish outside of the row `⊤`, a sum over a column has one term. -/
theorem colSum_eq {k : Cpy φ s} (hk : k.1.2.1 = ⊤) {x : Cpy φ s → D} (hx : ∀ k', k'.1.2.1 ≠ ⊤ → x k' = 0) :
    colSum φ s k.1.1 k.1.2.2 x = x k := by
  rw [colSum_apply, Finset.sum_eq_single k]
  · rw [ite_eq_left ⟨rfl, rfl⟩]
  · intro k' _ hne
    split_ifs with h
    · refine hx k' fun h1 => hne (Subtype.ext (Prod.ext h.1 (Prod.ext (h1.trans hk.symm) h.2)))
    · rfl
  · exact fun h => absurd (Finset.mem_univ k) h

theorem eq_zero_of_vv {t : ℝ} (ht0 : t ≠ 0) {x : Cpy φ s → D} (hx : ∀ k, vv φ s hb t k x = 0) : x = 0 := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0
  have h1 : ∀ k : Cpy φ s, k.1.2.1 ≠ ⊤ → k.1.2.2 = ⊥ → x k = 0 := fun k hr hc => by
    have h2 := hx k
    rw [vv_bot hb hr hc] at h2
    exact (smul_eq_zero.1 h2).resolve_left htc
  have h2 : ∀ k : Cpy φ s, k.1.2.1 ≠ ⊤ → x k = 0 := fun k hr => by
    by_cases hc : k.1.2.2 = ⊥
    · exact h1 k hr hc
    · have h3 := hx k
      rw [vv_else hb hr hc, h1 (botCol φ s hb k) hr rfl, sub_zero] at h3
      exact h3
  have h3 : ∀ k : Cpy φ s, k.1.2.1 = ⊤ → k.1.2.2 = ⊥ → x k = 0 := fun k hr hc => by
    have h4 := hx k
    rw [vv_top_bot hb hr hc, ← hc, colSum_eq hr h2] at h4
    exact h4
  funext k
  by_cases hr : k.1.2.1 = ⊤
  swap
  · exact h2 k hr
  by_cases hc : k.1.2.2 = ⊥
  · exact h3 k hr hc
  · have h4 := hx k
    rw [vv_top hb hr hc, smul_eq_zero] at h4
    have h5 := h4.resolve_left (inv_ne_zero htc)
    have h6 := h3 (botCol φ s hb k) hr rfl
    have h7 := colSum_eq (k := botCol φ s hb k) hr h2
    rw [h6] at h7
    change colSum φ s k.1.1 ⊥ x = 0 at h7
    rw [h7, sub_zero, colSum_eq hr h2] at h5
    exact h5

include hb ht in
theorem card_cpy : Fintype.card (Cpy φ s) = Fintype.card (A × Om P) + Fintype.card (Cpy₀ φ s) := by
  have h1 := Fintype.card_subtype_compl fun k : Cpy φ s => k.1.2.1 = ⊤ ∧ k.1.2.2 = ⊥
  have h2 := Fintype.card_subtype_le fun k : Cpy φ s => k.1.2.1 = ⊤ ∧ k.1.2.2 = ⊥
  have h3 : Fintype.card {k : Cpy φ s // k.1.2.1 = ⊤ ∧ k.1.2.2 = ⊥} = Fintype.card (A × Om P) := by
    refine Fintype.card_congr ⟨fun k => k.1.1.1, fun τ => ⟨org φ s hb ht τ, rfl, rfl⟩, fun k => ?_, fun τ => rfl⟩
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext k.2.1.symm k.2.2.symm)))
  have h4 : Fintype.card (Cpy₀ φ s) = Fintype.card (Cpy φ s) - Fintype.card (A × Om P) := by
    rw [← h3]
    exact h1
  rw [h3] at h2
  omega

end Construction

end FinInv.CompLat
