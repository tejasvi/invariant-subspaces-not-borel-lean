import FinInv.SpecCompLatN

/-!
# Lean statement: one step of the construction, with the condition for reflexivity (no proofs)

Paper: T. S. Tomar, "Compact lattices of invariant subspaces", version 3, **Proposition 4.6**, (a) to (e), with the
enlarged array of **Proposition 3.4**.

`stmt_next3` contains the parts (a) to (e) of `stmt_next2` (`FinInv/SpecCompLatN.lean`) and the following part (g).
Let `𝔉` be a set of sets `T` of pairs `(a, b)` of elements of `P'`. There is `ϖ > 0` such that for every `T ∈ 𝔉` and
every operator `B` on `E'` with `‖B‖ ≤ 1` the following holds. If `|⟨y, B x⟩| ≤ ϖ ‖x‖ ‖y‖` for all `(a, b) ∈ T`, all
`x` in the lower space of `a` and all `y` orthogonal to the upper space of `b`, then there is an operator `W` on `E`
that commutes with `S` such that `|⟨ι y, B ι x⟩ - ⟨y, W x⟩| ≤ ε ‖x‖ ‖y‖` for all `x, y ∈ E`. Here
`ι x = V (cp fun _ => x)`.

`Forcing φ I J 𝔉` is the hypothesis on `𝔉`. There are sets of labels `I_0 ⊆ I_1 ⊆ …` and `J_0 ⊆ J_1 ⊆ …`, of which only
the first five are used, such that `I_0` contains `⊤` and all `i` with `φ_α(i) ≠ ⊥` for some `α`, `J_0` contains `⊥` and
all `c` with `φ_α(c) ≠ ⊤` for some `α`, and for `l < 4`, `T ∈ 𝔉`, `i ∈ I_l` and `c ∈ J_l` there is `(a, b) ∈ T` with
`i ≰ b`, `a ≰ c`, `a ∈ I_{l+1}` and `b ∈ J_{l+1}`. For a nonempty closed set `S` of points of `X` and
`T = {(z⁻, z⁺) : z ∈ S}` this is what Lemmas 2.3 and 2.4 of the paper give, if `S` is not splitting and the step from
the lattice `P` to `P'` is fine enough; and in the same way for a compact family of such sets. One number `ϖ` serves for
all elements of `𝔉`.

**Differences from the paper.** The paper compares the compression of `B` with an element of the algebra `𝔐` of families
of polynomials. Here only an operator that commutes with `S` is asserted. There `B` is an operator on the array `Y`;
here it is an operator on `E'`, and the condition is on the lower and upper spaces of `E'`. The proof of Theorem 8.4
uses no more.

This file contains the statement only; `next3` in `FinInv/CompLatForceD.lean` proves it. The credits are in
`FinInv/SpecCompLatStep.lean`; according to the paper, Lemma 3.2 is a variant of a lemma of W. Yuan and Z. Ren, with the
same proof, the form of the four submodules in Lemma 3.3 is theirs, and so is the plan of the proofs of Lemma 2.3 and
Proposition 3.4; graphs were first used for this purpose by Lomonosov and Nazarov.
-/

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP.Base41

/-- The hypothesis on the family `𝔉` in part (g). -/
structure Forcing {P P' A : Type} [Lattice P] [BoundedOrder P] [Lattice P'] [BoundedOrder P'] (φ : A → P' →o P)
    (I J : ℕ → Set P') (𝔉 : Set (Set (P' × P'))) : Prop where
  nonempty : 𝔉.Nonempty
  row : ∀ i, (∃ α, φ α i ≠ ⊥) → i ∈ I 0
  col : ∀ c, (∃ α, φ α c ≠ ⊤) → c ∈ J 0
  top : ⊤ ∈ I 0
  bot : ⊥ ∈ J 0
  mono_row : ∀ l, I l ⊆ I (l + 1)
  mono_col : ∀ l, J l ⊆ J (l + 1)
  pair : ∀ l < 4, ∀ T ∈ 𝔉, ∀ i ∈ I l, ∀ c ∈ J l,
    ∃ p ∈ T, ¬ i ≤ p.2 ∧ ¬ p.1 ≤ c ∧ p.1 ∈ I (l + 1) ∧ p.2 ∈ J (l + 1)

/-- **One step**, Proposition 4.6 (a) to (e) with the conclusion of Proposition 3.4. -/
def stmt_next3 : Prop :=
  ∀ {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P'] [Fintype A]
    [Nonempty A] [Nontrivial P'] (lv : Lv (Om P)) (φ : A → P' →o P), (∀ α, φ α ⊥ = ⊥) → (∀ α, φ α ⊤ = ⊤) →
    ∀ (s : Bool) {ϱ δ ε : ℝ}, 0 < ϱ → 0 < δ → 0 < ε → ε < 1 →
    ∀ {Sig : Set ℂ}, SmallPoly Sig 0 → IsConnected Sig → (0 : ℂ) ∈ Sig → (∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) →
    ∀ Xi : Finset ℂ, (∀ ξ ∈ Xi, ξ ∈ Sig) →
    ∀ {I J : ℕ → Set P'} {𝔉 : Set (Set (P' × P'))}, Forcing φ I J 𝔉 →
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
      (∀ D : lv'.E →L[ℂ] lv'.E, ‖D‖ ≤ 1 → D * lv'.S = lv'.S * D → (∀ G ∈ lv'.lev.WW 2, D * G = G * D) →
        ∃ (b₀ b₁ : ℂ) (g : Om P' → ℂ[X]), (∀ p, X ^ 2 ∣ g p) ∧ ‖comb lv' b₀ b₁ g‖ ≤ 1 + ε ∧
          ∀ x, ‖D (V x) - comb lv' b₀ b₁ g (V x)‖ ≤ ε * ‖x‖) ∧
      -- (g)
      ∃ ϖ : ℝ, 0 < ϖ ∧ ∀ T ∈ 𝔉, ∀ B : lv'.E →L[ℂ] lv'.E, ‖B‖ ≤ 1 →
        (∀ p ∈ T, ∀ x ∈ bl lv'.lev (Sel false p.1), ∀ y, (∀ g ∈ bl lv'.lev (Sel true p.2), inner ℂ y g = 0) →
          ‖inner ℂ y (B x)‖ ≤ ϖ * ‖x‖ * ‖y‖) →
        ∃ W : lv.E →L[ℂ] lv.E, W * lv.S = lv.S * W ∧ ∀ x y : lv.E,
          ‖inner ℂ (V (cp fun _ => y)) (B (V (cp fun _ => x))) - inner ℂ y (W x)‖ ≤ ε * ‖x‖ * ‖y‖

end FinInv.CompLat
