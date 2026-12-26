import FinInv.CompLatCopies

/-!
# Lean statement: one step of the construction (no proofs)

Paper: T. S. Tomar, "Compact lattices of invariant subspaces", version 3, **Proposition 4.6**, (a) to (d).

`P` and `P'` are finite lattices, `E` is a level over `P` (`Lv (Om P)`): a finite-dimensional Hilbert space with an
operator `S` and blocks with the indices `(i, j)`, `i ≰ j`. `φ_α : P' → P`, `α ∈ A`, are increasing maps with
`φ_α(⊥) = ⊥` and `φ_α(⊤) = ⊤`. `stmt_next` gives a level `E'` over `P'` with blocks of larger dimension, an isometry
`V` of `E^K`, `K = {1, 2} × A`, into `E'`, an orthonormal family `r k` in the orthogonal complement of its range and
points `ν k ∈ Σ`, which include a given finite set `Ξ`. The isometries `I_κ` of the paper are the restrictions of `V`
to the copies, so `cj V (bd G)` is `∑_κ I_κ G_κ I_κ*`, and `dgo r ν` is the normal operator `M`.

* (a) `S'` is close to `∑_κ I_κ S I_κ* + M`.
* (b) For all `G_κ` in `𝒥(E)₁` there is a polynomial `q`, divisible by `z²`, with bounded weight and small on `Σ`,
  such that `q(S')` is in `𝒥(E')₁` and close to `∑_κ I_κ G_κ I_κ*`. Here `𝒥(E)₁` is `IsLevel.WW 2`.
* (c) `cp f` is the vector of `E^K` with the components `|K|^{-1/2} f κ`, so `V (cp fun _ => x)` is `ι x`. The vector
  `x'` of the paper, whose components are the projections of `x` onto the lower or upper spaces of `φ_α(L)`, is close
  to the lower space of `L`, and `ι x - x'` is close to the orthogonal complement of the upper space of `L`.
* (d) If `Ξ = ∅`, there is `μ > 0` such that for all `x, y ∈ E'` with norm at most `1/ε` that are at distance at most
  `R` from `ι v` and `ι w` there is `G ∈ 𝒥(E')₁` with `Re ⟨G x, y⟩ ≥ μ`, if for no `a ∈ P'` both `ι v` is close to the
  lower space of `a` and `ι w` is close to the orthogonal complement of the upper space of `a`. Here "close" means: at
  distance less than `√2 R + ε`. The number `μ` does not depend on `R`, `v`, `w`, `x`, `y`.

**Hypotheses on `Σ`.** `Σ` is connected, contains `0` and lies in the disc `|z| ≤ 1/8`, and every polynomial that
vanishes at `0` can be changed modulo `z^m`, for every `m`, such that it is small on `Σ` (`SmallPoly Sig 0`). The last
condition replaces the condition with `z₀` in (4.1) of the paper, which is used there only for Lemma 4.1. `wt q` is
`|q|₁ = ∑ j |c_j|` for `q = ∑ c_j z^j`.

**Differences from the paper.** In (d) the paper uses vectors of an auxiliary space `Y`; the form given here is the one
that is used in the proof of Proposition 7.1, Step 1, and it follows from (d) and the first statement of (c) in the
paper. Parts (e) and (f), on the commutant and on reducing subspaces, are not stated; for (e) see
`FinInv/SpecCompLatN.lean`. The dimension of the blocks of `E` is arbitrary. The inner product of Mathlib is linear in
the second variable, so `Re ⟨G x, y⟩` is `(inner ℂ y (G x)).re`.

**Credits.** According to the paper, the arrays, the construction in the proof of Lemma 3.1, Lemma 4.5 (joining many
copies), the space `E'` and Proposition 4.6 (a) to (c) for one map `φ` and `Σ = {0}`, and (d), are due to W. Yuan and Z.
Ren (Hexagon 2612.04896), sometimes with modifications; Lemmas 4.3 and 4.4 (joining two copies) to H. Liu and Q. Guo;
the method goes back to Claude (Anthropic), Hexagon 2612.00240. The normal operator for the prescribed spectrum is added
as in T. S. Tomar, "Continuous lattices of invariant subspaces", following the draft "Spectra of transitive contractions
and Halmos's third problem", which has no author's name. Lemmas 4.1 and 4.2 have their source in the same draft. Blocks
whose elements have components in different blocks of the preceding space, so that projections are averaged, were used
before for special classes of lattices in T. S. Tomar, "Continuous lattices of invariant subspaces" and "Operators with
a prescribed space of invariant subspaces".
-/

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP.Base41

/-- The vector with the components `|K|^{-1/2} f κ`. -/
noncomputable def cp {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V] (f : ι → V) :
    PiLp 2 fun _ : ι => V := WithLp.toLp 2 fun i => (((√(Fintype.card ι) : ℝ) : ℂ)⁻¹) • f i

/-- **One step**, Proposition 4.6 (a) to (d). -/
def stmt_next : Prop :=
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
        ∃ G ∈ lv'.lev.WW 2, μ ≤ (inner ℂ y (G x)).re)

end FinInv.CompLat
