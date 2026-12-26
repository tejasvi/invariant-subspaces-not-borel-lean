import FinInv.SpecContLat
import FinInv.Q81Step

/-!
# Levels with labels, and the steps between them

`L` is a complete lattice. This file has the definitions for the construction of an operator with `Lat T ≅ L`. They
follow T. S. Tomar, "Continuous lattices of invariant subspaces", version 2, Sections 2 to 4. The paper credits the
notion of a model, the graph step and the test step to H. Liu and Q. Guo.

* `CLevel L`: a level (`ISP.Base41.IsLevel`) with its own finite index set `I`, where each block `i` has a label `lab i
  ∈ L` and a lower bound `low i ≪ lab i`. Different blocks can have the same label.
* `𝔏.low_le f`: the blocks `i` with `low i ≤ f`. In the paper this is `I(f)`.
* `CLink 𝔏 𝔏'`: an injective map `inc` of the index sets, an isometry `V` of the copies of `E` into `E'` and a diagonal
  operator on an orthonormal family that is orthogonal to the range of `V`.
* `CStep`: the properties of all steps. They correspond to `Base0.Good'` (`FinInv/Base0E.lean`), without the element
  `T'` and without the fields `test`, `join` and `free`; these are replaced by the properties of the four kinds of steps
  below. New are the map `inc` of the index sets and the fields `lab_inc` and `low_inc`. The polynomials of the field
  `lift` are divisible by the power of `z` that belongs to the larger index set of `𝔏'`. And `perp` compares the blocks
  with `low i ≤ f` of the two levels, with an error `β` that can be prescribed.
* `IsSplit`, `IsGraph`, `IsTest`, `IsNormal`: the additional properties of the four kinds of steps.
-/

set_option linter.unusedSectionVars false

namespace FinInv.ContLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP.Base41

universe u

/-- A level with its own index set, labels and lower bounds. -/
structure CLevel (L : Type u) [CompleteLattice L] where
  /-- The index set. -/
  I : Type
  [fI : Fintype I]
  [dI : DecidableEq I]
  [nI : Nonempty I]
  /-- The space, the operator and the blocks. -/
  lv : Lv I
  /-- The labels of the blocks. -/
  lab : I → L
  /-- The lower bounds of the labels. -/
  low : I → L
  lab_ne : ∀ i, lab i ≠ ⊥
  low_lt : ∀ i, WayBelow (low i) (lab i)
  dim_ge : 2 * Fintype.card I + 3 ≤ lv.d

attribute [instance] CLevel.fI CLevel.dI CLevel.nI

variable {L : Type u} [CompleteLattice L]

/-- The exponent of a level: `2 |I|`. -/
def CLevel.B (𝔏 : CLevel L) : ℕ := Fintype.card (𝔏.I × Bool)

/-- The set `𝒲(E)` with the exponent of the level. -/
def CLevel.W (𝔏 : CLevel L) : Set (𝔏.lv.E →L[ℂ] 𝔏.lv.E) := 𝔏.lv.lev.WW 𝔏.B

/-- The blocks with `low i ≤ f`. -/
def CLevel.low_le (𝔏 : CLevel L) (f : L) (i : 𝔏.I) : Prop := 𝔏.low i ≤ f

/-- The sum of the norms of the projections onto the blocks. -/
noncomputable def CLevel.kap (𝔏 : CLevel L) : ℝ := ∑ i, ‖𝔏.lv.lev.pr i‖

/-- `u` is orthogonal to the blocks with `low i ≤ f`. -/
def CLevel.Perp (𝔏 : CLevel L) (f : L) (u : 𝔏.lv.E) : Prop :=
  ∀ x ∈ bl 𝔏.lv.lev (𝔏.low_le f), inner ℂ x u = 0

/-- The data that connect two levels. -/
structure CLink (𝔏 𝔏' : CLevel L) where
  /-- The map of the index sets. -/
  inc : 𝔏.I ↪ 𝔏'.I
  /-- The number of copies is `n + 2`. -/
  n : ℕ
  /-- The isometry. -/
  V : Cop 𝔏.lv.E (n + 1) →ₗᵢ[ℂ] 𝔏'.lv.E
  /-- The index set of the orthonormal family. -/
  κ : Type
  [fκ : Fintype κ]
  /-- The orthonormal family. -/
  r : κ → 𝔏'.lv.E
  /-- The entries of the diagonal operator. -/
  ν : κ → ℂ

attribute [instance] CLink.fκ

/-- The isometry `x ↦ 2^{-1/2} V (x, 0, …, 0, x)`. -/
noncomputable def CLink.J {𝔏 𝔏' : CLevel L} (K : CLink 𝔏 𝔏') : 𝔏.lv.E →ₗᵢ[ℂ] 𝔏'.lv.E := jmp K.V

/-- What every step provides. -/
structure CStep (Sig : Set ℂ) (n : ℕ) (𝔏 : CLevel L) (lam β : ℝ) (𝔏' : CLevel L) (lam' : ℝ) (K : CLink 𝔏 𝔏') :
    Prop where
  ortho : Orthonormal ℂ K.r
  range : ∀ k, iadj K.V (K.r k) = 0
  full : Full K.V K.r
  mem : ∀ k, K.ν k ∈ Sig
  near : ‖𝔏'.lv.S - (gam K.V 𝔏.lv.S + dgo K.r K.ν)‖ ≤ lam / 2
  lift : ∃ C : ℝ, 0 < C ∧ C * lam' ≤ 1 / ((n : ℝ) + 2) ∧ ∀ U ∈ 𝔏.W, ∀ U' ∈ 𝔏.W, ∃ q : ℂ[X], X ^ 𝔏'.B ∣ q ∧ wt q ≤ C ∧
    (∀ z ∈ Sig, ‖q.eval z‖ ≤ 1 / ((n : ℝ) + 2)) ∧ aeval 𝔏'.lv.S q ∈ 𝔏'.W ∧
    ‖aeval 𝔏'.lv.S q - cj K.V (dl (K.n + 1) U U')‖ ≤ lam / 2
  pos : 0 < lam'
  half : lam' ≤ lam / 2
  small : 2 * (𝔏'.lv.d : ℝ) * lam' ≤ (((n : ℝ) + 2) ^ 𝔏'.lv.d)⁻¹
  dim : 𝔏.lv.d < 𝔏'.lv.d
  lab_inc : ∀ i, 𝔏'.lab (K.inc i) = 𝔏.lab i
  low_inc : ∀ i, 𝔏.low i ≤ 𝔏'.low (K.inc i)
  block : ∀ i x, 𝔏.lv.lev.pr i x = x → 𝔏'.lv.lev.pr (K.inc i) (K.J x) = K.J x
  perp : ∀ f u, 𝔏.Perp f u → ∃ u', 𝔏'.Perp f u' ∧ ‖u' - K.J u‖ ≤ β * ‖u‖

/-- A splitting step: the last copy of each block `i` is close to a new block `φ i` with a smaller label. The lower
bound of `φ i` is at least that of `i`, and the new lower bound of `i` is at least the label of `φ i`. If `z` is in a
sum of blocks of the new level, the first component of `V^* z` is in the sum of the corresponding old blocks. The
elements of `F` that are way below a label are below the new lower bound, and `c₀` is a label of the new level. -/
def IsSplit (ϱ : ℝ) (c₀ : L) (F : Finset L) (𝔏 𝔏' : CLevel L) (K : CLink 𝔏 𝔏') : Prop :=
  (∃ φ : 𝔏.I → 𝔏'.I, ∀ i, WayBelow (𝔏'.lab (φ i)) (𝔏.lab i) ∧ 𝔏.low i ≤ 𝔏'.low (φ i) ∧
    𝔏'.lab (φ i) ≤ 𝔏'.low (K.inc i) ∧ ∀ x, 𝔏.lv.lev.pr i x = x →
      ∃ y, 𝔏'.lv.lev.pr (φ i) y = y ∧ ‖K.V (emb (Fin.last (K.n + 1)) x) - y‖ ≤ ϱ * ‖x‖) ∧
  (∀ P : 𝔏'.I → Prop, ∀ z ∈ bl 𝔏'.lv.lev P, iadj K.V z 0 ∈ bl 𝔏.lv.lev fun i => P (K.inc i)) ∧
  (∃ j, 𝔏'.lab j = c₀) ∧ ∀ i, ∀ b ∈ F, WayBelow b (𝔏.lab i) → b ≤ 𝔏'.low (K.inc i)

/-- The property of a graph step for a pair `(i, J)`; it is used when `lab i ≤ sup {lab j : j ∈ J}`. -/
def IsGraph (ϱ : ℝ) (𝔏 𝔏' : CLevel L) (K : CLink 𝔏 𝔏') (i : 𝔏.I) (J : Finset 𝔏.I) : Prop :=
  Function.Bijective K.inc ∧ ∀ x, 𝔏.lv.lev.pr i x = x →
    ∃ g : 𝔏.I → 𝔏'.lv.E, (∀ j ∈ J, 𝔏'.lv.lev.pr (K.inc j) (g j) = g j) ∧ ‖K.J x - ∑ j ∈ J, g j‖ ≤ ϱ * ‖x‖

/-- A test step. -/
def IsTest (n : ℕ) (𝔏 𝔏' : CLevel L) (lam' : ℝ) (K : CLink 𝔏 𝔏') : Prop :=
  Function.Bijective K.inc ∧ ∃ ϖ : ℝ, 0 < ϖ ∧ lam' ≤ ϖ / (4 * ((n : ℝ) + 1)) ∧
    ∀ x y : 𝔏'.lv.E, ‖x‖ ≤ (n : ℝ) + 1 → ‖y‖ ≤ (n : ℝ) + 1 →
      (∀ z z' : 𝔏.lv.E, ‖lm K.V x - z‖ < 1 / ((n : ℝ) + 1) → ‖lp' K.V y - z'‖ < 1 / ((n : ℝ) + 1) →
        Linked 𝔏.lv.lev z z') → ∃ U ∈ 𝔏'.W, ϖ ≤ (inner ℂ y (U x)).re

/-- A normal step: the points of `Ξ` occur as entries of the diagonal operator. -/
def IsNormal (Xi : Finset ℂ) (𝔏 𝔏' : CLevel L) (K : CLink 𝔏 𝔏') : Prop :=
  Function.Bijective K.inc ∧ ∀ ζ ∈ Xi, ∃ k, K.ν k = ζ

end FinInv.ContLat
