import FinInv.SpecSpace
import FinInv.SpecSpaceScheme
import FinInv.SpecCompLatFull
import FinInv.CompLatKSb

/-!
# Lean statements: from a scheme of finite sets and measures to an operator (no proofs)

This belongs to T. S. Tomar, "Operators with a prescribed space of invariant subspaces". The conditions `t1` to `t5` are
(S1) to (S5) in Proposition 2.2 of the paper, in an equivalent or slightly weaker form. For instance, `V_0` need not be
empty here.

Let `X` be a topological space, `Z ⊆ X`, and `o, ω ∈ Z`. A `Scheme X Z o ω` consists of finite sets `V_n`, `n ≥ 0`.
Let `L_n` be the lattice `V_n ∪ {0, 1}`, in which any two elements different from `0` and `1` are incomparable; this
is `KX (V n)`, with `0 = kbot` and `1 = ktop`. Further there are continuous maps `ν_n` of `X` into the probability
measures on `L_n`, and for every `z ∈ L_{n+1}` a probability measure `b_z` on `L_n` with rational values. Let
`η_n ≥ 0` be numbers with a finite sum.

* `ν_o`, `ν_ω`, `b_bot`, `b_top`: `ν_n(o) = δ_0`, `ν_n(ω) = δ_1`, `b_0 = δ_0`, `b_1 = δ_1`.
* `t1`: the image `∑_z ν_{n+1}(y)(z) b_z` has distance at most `η_n` from `ν_n(y)`, for all `y ∈ X`.
* `t2`: for `a ∈ Z` there is a set `N` of indices with `∑_{n ∈ N} ∑_z ν_{n+1}(a)(z)² = ∞` such that for `n ∈ N` every
  `b_z` with `ν_{n+1}(a)(z) > 0` has distance at most `η_n` from `ν_n(a)`.
* `t3`: for `y ∈ X \ Z` there are `k ≥ 2` different points `u_i ∈ Z` and numbers `c_i > 0` with
  `ν_n(y) = ∑_i c_i ν_n(u_i)` for all large `n`.
* `t4`: let `anc b l d z ⊆ L_l` be the set of the ancestors of `z ∈ L_{l+d}`, that is, the iterated supports of the
  measures `b`, and let `AncOf l a` be the set of the ancestors in `L_l` of all symbols that are charged by some
  `ν_{l+d}(a)`, `d ≥ 0`. If `a ≠ b` in `Z`, then `AncOf l a` and `AncOf l b` are disjoint for all large `l`.
* `t5`: let `im b l d z` be the image of the Dirac measure at `z ∈ L_{l+d}` in the measures on `L_l`. For every
  `ε > 0` and `L` and all large `n` there are `l ≥ L` and `d ≥ 1` with `l + d = n` such that every `im b l d z` has
  distance at most `ε` from `ν_l(c)` for some `c ∈ X`.

The statements.
* `stmt_phi`: for a set `Σ` in normal position there are an operator `T` on `ℓ²` with `σ(T) = Σ` and operators `Φ(y)`,
  `y ∈ X`, with `‖Φ(y)x‖² ≤ ⟨Φ(y)x, x⟩` such that `Φ` is continuous for the weak operator topology, `Φ(o) = 0`,
  `Φ(ω) = 1`, `Φ(y)` is the mixture `∑_i c_i Φ(u_i)` for `y ∉ Z`, and `Φ(a)` is an orthogonal projection for `a ∈ Z`.
* `stmt_operator`: if `X` is compact, then `Z` is homeomorphic to `Lat T` for an operator `T` with the properties in
  Theorem 1.1 of the paper. With a scheme for the compactification in `FinInv/SpaceExh.lean` this gives the theorem.

This file contains definitions and statements only. `stmt_phi` is proved in `FinInv/SpacePhi.lean`. `stmt_operator` is
proved in `FinInv/SpaceLat.lean`.
-/

namespace FinInv.Space

open ISP FinInv.CompLat FinInv.Q81 Filter Topology

universe u

/-- One instance for all lattices. -/
noncomputable instance instFintypeKX (V : Type) [Fintype V] : Fintype (KX V) := inferInstanceAs (Fintype (V ⊕ Bool))

section Ancestors

variable {V : ℕ → Type} [∀ n, Fintype (V n)] (b : ∀ n, KX (V (n + 1)) → KX (V n) → ℝ)

/-- The ancestors in `L_l` of an element of `L_{l+d}`. -/
def anc (l : ℕ) : ∀ d, KX (V (l + d)) → Set (KX (V l))
  | 0, z => {z}
  | d + 1, z => {v | ∃ u : KX (V (l + d)), 0 < b (l + d) z u ∧ v ∈ anc l d u}

/-- The image of the Dirac measure at an element of `L_{l+d}`. -/
noncomputable def im (l : ℕ) : ∀ d, KX (V (l + d)) → KX (V l) → ℝ
  | 0, z => dir z
  | d + 1, z => fun v => ∑ u : KX (V (l + d)), b (l + d) z u * im l d u v

variable {X : Type u} (ν : ∀ n, X → KX (V n) → ℝ)

/-- The ancestors of all symbols that are charged by `a`. -/
def AncOf (l : ℕ) (a : X) : Set (KX (V l)) := {v | ∃ (d : ℕ) (z : KX (V (l + d))), 0 < ν (l + d) a z ∧ v ∈ anc b l d z}

end Ancestors

/-- A scheme. -/
structure Scheme (X : Type u) [TopologicalSpace X] (Z : Set X) (o ω : X) where
  /-- The sets. -/
  V : ℕ → Type
  [fin : ∀ n, Fintype (V n)]
  /-- The measures of the points. -/
  ν : ∀ n, X → KX (V n) → ℝ
  /-- The measures of the symbols. -/
  b : ∀ n, KX (V (n + 1)) → KX (V n) → ℝ
  /-- The errors. -/
  η : ℕ → ℝ
  o_mem : o ∈ Z
  ω_mem : ω ∈ Z
  η_nonneg : ∀ n, 0 ≤ η n
  η_sum : Summable η
  ν_cont : ∀ n v, Continuous fun y => ν n y v
  ν_prob : ∀ n y, IsProb Finset.univ (ν n y)
  ν_o : ∀ n, ν n o = dir kbot
  ν_ω : ∀ n, ν n ω = dir ktop
  b_prob : ∀ n z, IsProb Finset.univ (b n z)
  b_rat : ∀ n z, IsRat (b n z)
  b_bot : ∀ n, b n kbot = dir kbot
  b_top : ∀ n, b n ktop = dir ktop
  t1 : ∀ n y, ell1 Finset.univ (fun v => ∑ z, ν (n + 1) y z * b n z v - ν n y v) ≤ η n
  t2 : ∀ a ∈ Z, ∃ N : ℕ → Prop,
    (∀ n, N n → ∀ z, 0 < ν (n + 1) a z → ell1 Finset.univ (fun v => b n z v - ν n a v) ≤ η n) ∧
    ∃ θ : ℕ → ℝ, (∀ n, 0 ≤ θ n) ∧ (∀ n, ¬ N n → θ n = 0) ∧ (∀ n, N n → θ n ≤ ∑ z, ν (n + 1) a z ^ 2) ∧
      Tendsto (fun M => ∑ n ∈ Finset.range M, θ n) atTop atTop
  t3 : ∀ y ∉ Z, ∃ (m k : ℕ) (u : Fin k → X) (c : Fin k → ℝ), 2 ≤ k ∧ Function.Injective u ∧
    (∀ i, u i ∈ Z) ∧ (∀ i, 0 < c i) ∧ ∀ n ≥ m, ν n y = fun v => ∑ i, c i * ν n (u i) v
  t4 : ∀ a ∈ Z, ∀ a' ∈ Z, a ≠ a' → ∃ M, ∀ l ≥ M, Disjoint (AncOf b ν l a) (AncOf b ν l a')
  t5 : ∀ ε : ℝ, 0 < ε → ∀ L : ℕ, ∃ M, ∀ n ≥ M, ∃ l d, l + d = n ∧ L ≤ l ∧ 1 ≤ d ∧ ∀ z : KX (V (l + d)), ∃ c : X,
    ell1 Finset.univ (fun v => im b l d z v - ν l c v) ≤ ε

attribute [instance] Scheme.fin

/-- **The operators `Φ(y)`.** -/
def stmt_phi : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (Z : Set X) (o ω : X), Scheme X Z o ω →
    ∀ Sig : Set ℂ, SmallPoly Sig 0 → IsConnected Sig → IsClosed Sig → (0 : ℂ) ∈ Sig → (∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) →
      ∃ (T : ell2 →L[ℂ] ell2) (Φ : X → ell2 →L[ℂ] ell2), spectrum ℂ T = Sig ∧
        (∀ y x, ‖Φ y x‖ ^ 2 ≤ (inner ℂ (Φ y x) x : ℂ).re) ∧
        (∀ x w, Continuous fun y => (inner ℂ (Φ y x) w : ℂ)) ∧ Φ o = 0 ∧ Φ ω = 1 ∧
        (∀ y ∉ Z, ∃ (k : ℕ) (u : Fin k → X) (c : Fin k → ℝ), 2 ≤ k ∧ Function.Injective u ∧ (∀ i, u i ∈ Z) ∧
          (∀ i, 0 < c i) ∧ Φ y = ∑ i, (c i : ℂ) • Φ (u i)) ∧
        ∀ a ∈ Z, Φ a * Φ a = Φ a ∧ ∀ x w, (inner ℂ (Φ a x) w : ℂ) = inner ℂ x (Φ a w)

/-- **The operator of a scheme.** -/
def stmt_operator : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] (Z : Set X) (o ω : X), o ≠ ω → Scheme X Z o ω →
    ∀ Sig : Set ℂ, IsCompact Sig → IsConnected Sig →
      ∃ (T : ell2 →L[ℂ] ell2) (e : ↥Z ≃ ↥(Lat T)), spectrum ℂ T = Sig ∧
        @IsHomeomorph ↥Z ↥(Lat T) _ (strongLat T) e ∧
        (∀ a : ↥Z, (a : X) = o → (e a : Submodule ℂ ell2) = ⊥) ∧
        (∀ a : ↥Z, (a : X) = ω → (e a : Submodule ℂ ell2) = ⊤) ∧
        (∀ a b : ↥Z, a ≠ b → (a : X) ≠ o → (a : X) ≠ ω → (b : X) ≠ o → (b : X) ≠ ω →
          (e a : Submodule ℂ ell2) ⊓ (e b : Submodule ℂ ell2) = ⊥ ∧
            ((e a : Submodule ℂ ell2) ⊔ (e b : Submodule ℂ ell2)).topologicalClosure = ⊤) ∧
        ∀ a : ↥Z, (a : X) ≠ o → (a : X) ≠ ω → ¬ FiniteDimensional ℂ ↥(e a : Submodule ℂ ell2) ∧
          ¬ FiniteDimensional ℂ ↥((e a : Submodule ℂ ell2)ᗮ)

end FinInv.Space
