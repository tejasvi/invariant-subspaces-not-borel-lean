import FinInv.SpecCompLatStep

/-!
# Lean statement: one step of the construction, with the part on commuting operators (no proofs)

Paper: T. S. Tomar, "Compact lattices of invariant subspaces", version 3, **Proposition 4.6**, (a) to (e).

`stmt_next2` contains `stmt_next` of `FinInv/SpecCompLatStep.lean`, where the notation and the credits are, and part
(e): let `D` be an operator on `E'` with `‖D‖ ≤ 1` that commutes with `S'` and with all elements of `𝒥(E')₁`. There are
numbers `b₀`, `b₁` and polynomials `g_p`, divisible by `z²`, such that `D' = b₀ + b₁ S' + ∑_p g_p(S') pr_p` (`comb`)
satisfies `‖D'‖ ≤ 1 + ε` and `‖D x - D' x‖ ≤ ε ‖x‖` for all `x` in the range of `V`, that is, in the sum of the copies
of `E`.

**Differences from the paper.** There the last inequality holds for all `x` in the sum of two copies of an auxiliary
space `Y` that contains the copies of `E`. So (e) is weaker here; it is the form that is used in the proof of
Proposition 8.2, where `x` is in the space of the preceding level. Part (f), on reducing subspaces, is not stated; see
`FinInv/CompLatRed.lean`.

This file contains the statement only; `next2` in `FinInv/CompLatNNext.lean` proves it.

**Credits.** According to the paper, the additional summand and the proof of part (e) are those of W. Yuan and Z. Ren.
Here the summand has a different norm; see `FinInv/CompLatNSpace.lean`.
-/

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP.Base41

/-- The operator `b₀ + b₁ S + ∑_p g_p(S) pr_p` on a level. -/
noncomputable def comb {I : Type} [Fintype I] [DecidableEq I] (L : Lv I) (b₀ b₁ : ℂ) (g : I → ℂ[X]) : L.E →L[ℂ] L.E :=
  b₀ • 1 + b₁ • L.S + ∑ p, aeval L.S (g p) * L.lev.pr p

/-- **One step**, Proposition 4.6 (a) to (e). -/
def stmt_next2 : Prop :=
  ∀ {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P'] [Fintype A]
    [Nonempty A] [Nontrivial P'] (lv : Lv (Om P)) (φ : A → P' →o P), (∀ α, φ α ⊥ = ⊥) → (∀ α, φ α ⊤ = ⊤) →
    ∀ (s : Bool) {ϱ δ ε : ℝ}, 0 < ϱ → 0 < δ → 0 < ε → ε < 1 →
    ∀ {Sig : Set ℂ}, SmallPoly Sig 0 → IsConnected Sig → (0 : ℂ) ∈ Sig → (∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) →
    ∀ Xi : Finset ℂ, (∀ ξ ∈ Xi, ξ ∈ Sig) →
    ∃ (lv' : Lv (Om P')) (V : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] lv'.E) (κ : Type) (_ : Fintype κ) (r : κ → lv'.E)
      (ν : κ → ℂ), lv.d < lv'.d ∧ Orthonormal ℂ r ∧ (∀ k, iadj V (r k) = 0) ∧ (∀ k, ν k ∈ Sig) ∧
      (∀ ξ ∈ Xi, ∃ k, ν k = ξ) ∧
      -- (a)
      ‖lv'.S - (cj V (bd fun _ => lv.S) + dgo r ν)‖ < δ ∧
      -- (b)
      (∃ C : ℝ, 0 < C ∧ ∀ G : Bool × A → lv.E →L[ℂ] lv.E, (∀ i, G i ∈ lv.lev.WW 2) →
        ∃ q : ℂ[X], X ^ 2 ∣ q ∧ wt q ≤ C ∧ (∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) ∧ aeval lv'.S q ∈ lv'.lev.WW 2 ∧
          ‖aeval lv'.S q - cj V (bd G)‖ < δ) ∧
      -- (c)
      (∀ (x : lv.E) (L : P'), (∃ y ∈ bl lv'.lev (Sel false L),
          ‖V (cp fun i => selProj lv.lev s (φ i.2 L) x) - y‖ ≤ ϱ * ‖x‖) ∧
        ∃ y, (∀ g ∈ bl lv'.lev (Sel true L), inner ℂ y g = 0) ∧
          ‖V (cp fun i => x - selProj lv.lev s (φ i.2 L) x) - y‖ ≤ ϱ * ‖x‖) ∧
      -- (d)
      (Xi = ∅ → ∃ μ : ℝ, 0 < μ ∧ ∀ (R : ℝ) (v w : lv.E) (x y : lv'.E), ‖x‖ ≤ 1 / ε → ‖y‖ ≤ 1 / ε →
        ‖x - V (cp fun _ => v)‖ ≤ R → ‖y - V (cp fun _ => w)‖ ≤ R →
        (∀ a : P', (∀ g ∈ bl lv'.lev (Sel false a), √2 * R + ε ≤ ‖V (cp fun _ => v) - g‖) ∨
          ∀ g, (∀ u ∈ bl lv'.lev (Sel true a), inner ℂ g u = 0) → √2 * R + ε ≤ ‖V (cp fun _ => w) - g‖) →
        ∃ G ∈ lv'.lev.WW 2, μ ≤ (inner ℂ y (G x)).re) ∧
      -- (e)
      ∀ D : lv'.E →L[ℂ] lv'.E, ‖D‖ ≤ 1 → D * lv'.S = lv'.S * D → (∀ G ∈ lv'.lev.WW 2, D * G = G * D) →
        ∃ (b₀ b₁ : ℂ) (g : Om P' → ℂ[X]), (∀ p, X ^ 2 ∣ g p) ∧ ‖comb lv' b₀ b₁ g‖ ≤ 1 + ε ∧
          ∀ x, ‖D (V x) - comb lv' b₀ b₁ g (V x)‖ ≤ ε * ‖x‖

end FinInv.CompLat
