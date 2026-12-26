import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Lean statement: one phase of the scheme of finite sets and measures (no proofs)

This belongs to T. S. Tomar, "Operators with a prescribed space of invariant subspaces", Section 2. The scheme is that
of Proposition 2.2 of the paper: every level has its own finite set of symbols, and at the beginning of a phase the
symbols correspond to points of `Z`. The construction differs in details. For instance, a phase is defined here with
infinitely many refresh rounds, of which `2^k` are used (`FinInv/SpaceChain.lean`).

Let `X` be a compact metric space and `A` a dense subset (the space `Z`). A *level* is a finite set `L` of symbols
with a continuous map `ν` of `X` into the probability measures on `L`. For consecutive levels every symbol `z` of the
second one has a measure `b_z` on the first one with rational values.

* `dir a`: the Dirac measure at `a`. `IsProb L μ`: `μ` is a probability measure on `L`. `ell1 L f`: the norm
  `∑_{v ∈ L} |f v|`.
* `Stage A`: the end of a phase: a level, the points `w_i ∈ A` of the last phase and the measures `ρ(y)` on these
  points at its beginning, and the symbols `sy i` of the level that belong to these points.
* `Stage.Near st F`: near `F` the measure `ν(y)` is close to `∑_i ρ(y)_i δ_{sy i}`. For the phase before the current
  one `F` is the set of the points of `X \ A` that have been treated.
* `Phase st F₀ F₁ U₁ U₂ ε η`: the next phase, which treats the points of the compact set `F₁ ⊇ F₀`. It consists of a
  *touch*, that introduces new points `w_i` and the measures `x(y)` on them, and of the *refresh rounds*
  `i = 1, 2, …`. The symbols in the rounds are functions `Fin k → ℕ`; `ver i j` is the symbol in the round `i` that
  belongs to the point `w_j`.
  - `touch_t1`, `t1`: the image of the new measure under `b` is close to the old one.
  - `t2`, `sq`: outside the neighbourhood `U₂` of `F₁` this holds for each `b_z` with `ν(y)(z) > 0`, and the sum of
    the squares of the weights is at least `2^{-k}`, where `k` is the number of the points `w_j`. It does not depend
    on the round.
  - `touch_supp`, `loc`, `supp`, `b_supp`: the conditions on the supports. A symbol that is charged by `ν(y)` has only
    ancestors `w_j` that are charged by `x(y)`, and these are near `y` or, for `y ∈ U₁`, have been charged by `ρ(y)`.
  - `frozen`, `two`, `t3`: for `y ∈ F₀` the measure `x(y)` is `ρ(y)`; for the other `y ∈ F₁` it charges at least two
    points; and in all rounds `ν(y) = ∑_j x(y)_j ν(w_j)` for `y ∈ F₁`.
  - `touch_t5`, `t5`: the image of the Dirac measure at a symbol `z` at the beginning of the phase is close to `x(c)`
    for a point `c ∈ X`; `img b L i z` is this image.
* `stmt_phase`: such a phase exists for all compact sets `F₀ ⊆ F₁` with `F₁ ∩ A = ∅`, all open neighbourhoods `U₁` of
  `F₀` and `U₂` of `F₁` and all positive errors, if the last stage is near `F₀`. The number of the rounds is not
  bounded. After every round there is again a stage that is near `F₁` (`Phase.stage` and `Phase.near_stage` in
  `FinInv/SpacePhase.lean`).

This file contains definitions and a statement only; `phase` in `FinInv/SpacePhase.lean` proves it.
-/

namespace FinInv.Space

open Classical

/-- The Dirac measure. -/
noncomputable def dir {S : Type} (a : S) : S → ℝ := fun v => if v = a then 1 else 0

/-- `μ` is a probability measure on `L`. -/
structure IsProb {S : Type} (L : Finset S) (μ : S → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ μ v
  zero : ∀ v, v ∉ L → μ v = 0
  sum : ∑ v ∈ L, μ v = 1

/-- The norm. -/
def ell1 {S : Type} (L : Finset S) (f : S → ℝ) : ℝ := ∑ v ∈ L, |f v|

/-- All values are rational. -/
def IsRat {S : Type} (μ : S → ℝ) : Prop := ∀ v, ∃ q : ℚ, μ v = q

universe u

/-- The end of a phase. -/
structure Stage {X : Type u} [MetricSpace X] (A : Set X) where
  /-- The type of the symbols. -/
  S : Type
  /-- The symbols. -/
  L : Finset S
  /-- The measures. -/
  ν : X → S → ℝ
  /-- The number of the points. -/
  k : ℕ
  /-- The points. -/
  w : Fin k → X
  /-- The measures at the beginning of the phase. -/
  ρ : X → Fin k → ℝ
  /-- The symbols of the points. -/
  sy : Fin k → S
  ν_cont : ∀ v, Continuous fun y => ν y v
  ν_prob : ∀ y, IsProb L (ν y)
  w_inj : Function.Injective w
  w_mem : ∀ i, w i ∈ A
  ρ_cont : ∀ i, Continuous fun y => ρ y i
  ρ_prob : ∀ y, IsProb Finset.univ (ρ y)
  ρ_w : ∀ i, ρ (w i) = dir i
  ν_w : ∀ i, ν (w i) = dir (sy i)
  sy_mem : ∀ i, sy i ∈ L

/-- Near `F` the measures are given by those at the points `w_i`. -/
def Stage.Near {X : Type u} [MetricSpace X] {A : Set X} (st : Stage A) (F : Set X) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ U : Set X, IsOpen U ∧ F ⊆ U ∧ ∀ y ∈ U,
    ell1 st.L (fun v => ∑ i, st.ρ y i * dir (st.sy i) v - st.ν y v) ≤ η

/-- The image of the Dirac measure at `z` at the beginning of the phase. -/
noncomputable def img {S : Type} (b : ℕ → S → S → ℝ) (L : ℕ → Finset S) : ℕ → S → S → ℝ
  | 0, z => dir z
  | i + 1, z => fun u => ∑ v ∈ L i, b i z v * img b L i v u

/-- One phase. -/
structure Phase {X : Type u} [MetricSpace X] {A : Set X} (st : Stage A) (F₀ F₁ U₁ U₂ : Set X) (ε : ℝ) (η : ℕ → ℝ) where
  /-- The number of the new points. -/
  m : ℕ
  /-- The points. -/
  w : Fin (st.k + m) → X
  /-- The measures at the beginning. -/
  x : X → Fin (st.k + m) → ℝ
  /-- The measures `b` of the touch. -/
  tb : Fin (st.k + m) → st.S → ℝ
  /-- The symbols of the rounds. -/
  L : ℕ → Finset (Fin (st.k + m) → ℕ)
  /-- The measures of the rounds. -/
  ν : ℕ → X → (Fin (st.k + m) → ℕ) → ℝ
  /-- The measures `b` of the rounds. -/
  b : ℕ → (Fin (st.k + m) → ℕ) → (Fin (st.k + m) → ℕ) → ℝ
  /-- The symbols of the points. -/
  ver : ℕ → Fin (st.k + m) → Fin (st.k + m) → ℕ
  -- the touch
  w_inj : Function.Injective w
  w_mem : ∀ i, w i ∈ A
  w_old : ∀ i, w (Fin.castAdd m i) = st.w i
  x_cont : ∀ i, Continuous fun y => x y i
  x_prob : ∀ y, IsProb Finset.univ (x y)
  x_w : ∀ i, x (w i) = dir i
  tb_prob : ∀ i, IsProb st.L (tb i)
  tb_rat : ∀ i, IsRat (tb i)
  tb_old : ∀ i, tb (Fin.castAdd m i) = dir (st.sy i)
  touch_supp : ∀ i v, 0 < tb i v → 0 < st.ν (w i) v
  touch_t1 : ∀ y, ell1 st.L (fun v => ∑ i, x y i * tb i v - st.ν y v) ≤ η 0
  touch_t5 : ∀ i, ell1 st.L (fun v => tb i v - st.ν (w i) v) ≤ η 0
  loc : ∀ y i, 0 < x y i → dist y (w i) < ε ∨ y ∈ U₁ ∧ ∃ i₀, i = Fin.castAdd m i₀ ∧ 0 < st.ρ y i₀
  frozen : ∀ y ∈ F₀, x y = Fin.append (st.ρ y) fun _ => 0
  two : ∀ y ∈ F₁, y ∉ F₀ → ∃ i j, i ≠ j ∧ 0 < x y i ∧ 0 < x y j
  -- the rounds
  ver_zero : ∀ i, ver 0 i = Pi.single i 1
  L_zero : L 0 = Finset.univ.image (ver 0)
  ν_zero : ∀ y i, ν 0 y (ver 0 i) = x y i
  ver_mem : ∀ n i, ver n i ∈ L n
  ver_inj : ∀ n, Function.Injective (ver n)
  ν_cont : ∀ n v, Continuous fun y => ν n y v
  ν_prob : ∀ n y, IsProb (L n) (ν n y)
  ν_w : ∀ n i, ν n (w i) = dir (ver n i)
  b_prob : ∀ n, ∀ z ∈ L (n + 1), IsProb (L n) (b n z)
  b_rat : ∀ n, ∀ z ∈ L (n + 1), IsRat (b n z)
  b_ver : ∀ n i, b n (ver (n + 1) i) = dir (ver n i)
  t1 : ∀ n y, ell1 (L n) (fun v => ∑ z ∈ L (n + 1), ν (n + 1) y z * b n z v - ν n y v) ≤ η (n + 1)
  t2 : ∀ n, ∀ y ∉ U₂, ∀ z, 0 < ν (n + 1) y z → ell1 (L n) (fun v => b n z v - ν n y v) ≤ η (n + 1)
  sq : ∀ n, ∀ y ∉ U₂, (1 / 2 : ℝ) ^ (st.k + m) ≤ ∑ z ∈ L (n + 1), ν (n + 1) y z ^ 2
  supp : ∀ n y z, 0 < ν n y z → ∀ j, 0 < z j → 0 < x y j
  b_supp : ∀ n, ∀ z ∈ L (n + 1), ∀ v, 0 < b n z v → ∀ j, 0 < v j → 0 < z j
  t3 : ∀ n, ∀ y ∈ F₁, ν n y = fun v => ∑ j, x y j * dir (ver n j) v
  near : ∀ n, ∀ δ : ℝ, 0 < δ → ∃ U : Set X, IsOpen U ∧ F₁ ⊆ U ∧ ∀ y ∈ U,
    ell1 (L n) (fun v => ∑ j, x y j * dir (ver n j) v - ν n y v) ≤ δ
  t5 : ∀ n, ∀ z ∈ L n, ∃ c : X, ell1 (L 0) (fun v => img b L n z v - ν 0 c v) ≤ ∑ i ∈ Finset.range n, η (i + 1)

/-- **One phase of the scheme.** -/
def stmt_phase : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] (A : Set X), Dense A →
    ∀ (st : Stage A) (F₀ F₁ U₁ U₂ : Set X), IsCompact F₀ → IsCompact F₁ → F₀ ⊆ F₁ → Disjoint F₁ A →
      IsOpen U₁ → F₀ ⊆ U₁ → IsOpen U₂ → F₁ ⊆ U₂ → st.Near F₀ →
      ∀ (ε : ℝ) (η : ℕ → ℝ), 0 < ε → (∀ n, 0 < η n) → Nonempty (Phase st F₀ F₁ U₁ U₂ ε η)

end FinInv.Space
