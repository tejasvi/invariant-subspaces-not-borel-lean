import FinInv.CompLatForceB

/-!
# The step with the forced array

`next_forced`: Proposition 4.6 (a) to (d) as in `stmt_next` (`FinInv/SpecCompLatStep.lean`), and part (g) of
`stmt_next3` (`FinInv/SpecCompLatForce.lean`), of T. S. Tomar, "Compact lattices of invariant subspaces", version 3.
The proof is that of `next` in `FinInv/CompLatNext.lean`, with the array of `exists_forced` in place of that of
`exists_arr`. The other parts of the step hold for every array. `PG` is part (g) for given data.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 FinInv.ContLat ISP.Base41 Classical Filter Topology

/-- Part (g), with the number `ϖ`. -/
def PG {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P'] [Fintype A]
    [Nonempty A] (lv : Lv (Om P)) (ε : ℝ) (L₁ : Lv (Om P')) (V : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] L₁.E)
    (𝔉 : Set (Set (P' × P'))) (ϖ : ℝ) : Prop :=
  ∀ T ∈ 𝔉, ∀ B : L₁.E →L[ℂ] L₁.E, ‖B‖ ≤ 1 →
    (∀ p ∈ T, ∀ x ∈ bl L₁.lev (Sel false p.1), ∀ y, (∀ g ∈ bl L₁.lev (Sel true p.2), inner ℂ y g = 0) →
      ‖inner ℂ y (B x)‖ ≤ ϖ * ‖x‖ * ‖y‖) →
    ∃ W : lv.E →L[ℂ] lv.E, W * lv.S = lv.S * W ∧ ∀ x y : lv.E,
      ‖inner ℂ (V (cp fun _ => y)) (B (V (cp fun _ => x))) - inner ℂ y (W x)‖ ≤ ε * ‖x‖ * ‖y‖

/-- **The step with the forced array**, without the additional summand. -/
theorem next_forced :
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
      -- (g)
      ∃ ϖ : ℝ, 0 < ϖ ∧ PG lv ε lv' V 𝔉 ϖ := by
  intro P P' A _ _ _ _ _ _ _ _ _ lv φ hb ht s ϱ δ ε hϱ hδ hε hε1 Sig hJ hSc h0S hS8 Xi hXi I J 𝔉 hF
  -- a smaller error
  have hWn : max ‖lv.S‖ (1 / 8) < 1 := max_lt lv.lev.norm (by norm_num)
  obtain ⟨δ₀, hδ₀, hδ₀1, hδ₀2⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < δ / 2 ∧ max ‖lv.S‖ (1 / 8) + δ₀ < 1 := by
    refine ⟨min (δ / 4) ((1 - max ‖lv.S‖ (1 / 8)) / 2), lt_min (by linarith) (by linarith), ?_, ?_⟩
    · have := min_le_left (δ / 4) ((1 - max ‖lv.S‖ (1 / 8)) / 2)
      linarith
    · have := min_le_right (δ / 4) ((1 - max ‖lv.S‖ (1 / 8)) / 2)
      linarith
  -- the space `D` and the array
  obtain ⟨c₀, hc₀, hcoeff⟩ := exists_coeff lv.lev
  have hdc : (0 : ℝ) ≤ lv.d * c₀ := mul_nonneg (Nat.cast_nonneg _) hc₀
  obtain ⟨t, ht0, ht1, ht2, ht3, ht4⟩ := exists_size hδ₀ hdc
  obtain ⟨D, _, _, _, z, u, hz, hzt⟩ := exists_module lv.lev.pos ht0 ht1
  obtain ⟨a, ha𝔉⟩ := exists_forced (φ := φ) (s := s) (h := lv.lev) hz hb ht hϱ hF (half_pos hε)
  obtain ⟨ϖ, hϖ, hg⟩ := exists_varpi a hε ha𝔉
  -- the norm of `E'`
  obtain ⟨κ, lam, hκ, hlam, k1, k2, k3, k4⟩ := exists_lam_pair (n := Fintype.card (Om P')) (m := Fintype.card P')
    (M := 1 / ε) (η := ε / 2) (by positivity) (by positivity)
    (norm_nonneg (a.Φ : (PiLp 2 fun _ : a.K => D) →L[ℂ] YSp A lv.E a.K₀ D))
    (norm_nonneg (a.Φ.symm : YSp A lv.E a.K₀ D →L[ℂ] PiLp 2 fun _ : a.K => D))
  -- the space for the blocks
  have hCC0 : 0 ≤ cst₁ a.Φ lam P' * cst₂ a.Φ lam P' := mul_nonneg (cst₁_nonneg a.Φ) (cst₂_nonneg a.Φ)
  obtain ⟨θ, hθ, hθ1, -, hθ2, -⟩ := exists_size hδ₀ hCC0
  have hc : (0 : ℝ) ≤ lv.d * (lv.d * c₀) := mul_nonneg (Nat.cast_nonneg _) hdc
  have hnum1 : cst₁ a.Φ lam P' * cst₂ a.Φ lam P' * θ + t ≤ δ₀ := by linarith
  have hnum2 : cst₁ a.Φ lam P' * cst₂ a.Φ lam P' * θ + lv.d * c₀ * t ≤ δ₀ := by linarith
  have hnum3 : δ₀ < δ := by linarith
  have hnum4 : 2 * δ₀ < δ := by linarith
  have hct : (0 : ℝ) ≤ lv.d * c₀ * t := mul_nonneg hdc ht0.le
  have hco : ∀ G ∈ lv.lev.WW 2, ∃ g : Om P → ℂ[X], (∀ p, X ^ 2 ∣ g p) ∧ (∀ p, wt (g p) ≤ lv.d * (lv.d * c₀)) ∧
      G = ∑ p, aeval lv.S (g p) * lv.lev.pr p ∧ ∀ p, ‖aeval z (g p)‖ ≤ lv.d * c₀ * t := fun G hG => by
    obtain ⟨g, g1, g2, g3, g4⟩ := hcoeff G hG
    exact ⟨g, g1, g2, g3, g4 ht0.le ht1.le hzt⟩
  have hfd : Module.finrank ℂ D = lv.d := by rw [hz.finrank, Fintype.card_unit, one_mul]
  obtain ⟨p₀⟩ : Nonempty (Om P') := ⟨⟨(⊤, ⊥), fun h => bot_ne_top (le_antisymm bot_le h)⟩⟩
  obtain ⟨b⟩ := exists_blk a.K hz hc hzt hθ hθ1 hε hJ hSc h0S hS8 hXi
  have hdim : lv.d < b.m := by
    have g1 := b.dim
    have g2 := lv.lev.pos
    omega
  have ha := (part_a a hlam b.orth ht0.le b.Z₀_e b.e_Z₀ b.norm_Z₀ hzt b.e_r b.near).trans hnum1
  have hn := norm_lt_one a hlam b.orth hS8 b.ortho b.e_r b.mem hδ₀2 ha
  obtain ⟨C, hC, hb'⟩ := part_b'' a hlam b hn hct ht4 hδ₀ hnum2 hco
  have hc' := part_c a hlam b.orth b.lev hn
  exact ⟨{ E := GSp a.row a.col a.Φ b.e lam, S := lft a.row a.col a.Φ b.e hlam b.W,
            v := fun p => gl a.row a.col a.Φ b.e hlam (sg p (b.w ())), d := b.m,
            lev := lft_level a.Φ hlam b.lev hn }, VV a.Φ hlam b.orth a.not_le, Om P' × b.κ, inferInstance,
    rb a.row a.col a.Φ b.e hlam b.r, fun q => b.ν q.2, hdim, orthonormal_rb a.Φ hlam b.ortho b.e_r,
    iadj_VV_rb a hlam b.orth b.e_r, fun q => b.mem q.2,
    fun ξ hξ => (b.sub ξ hξ).elim fun k hk => ⟨(p₀, k), hk⟩, lt_of_le_of_lt ha hnum3,
    ⟨C, hC, fun G hG => (hb' G hG).imp fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1,
      lt_of_le_of_lt hq.2.2.2.2 hnum4⟩⟩, hc',
    fun hX => part_d' a hlam b.orth b.lev hn hε hκ k1 k2 k3 k4 (b.reach hX), ϖ, hϖ,
    fun T hT B hB hBT => gl_forced a hlam b.orth b.lev hn (hg T hT) B hB hBT⟩

end FinInv.CompLat
