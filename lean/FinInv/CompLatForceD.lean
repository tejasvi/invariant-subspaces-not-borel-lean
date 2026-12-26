import FinInv.CompLatForceC
import FinInv.CompLatNNext

/-!
# One step of the construction, with the condition for reflexivity

`next3 : stmt_next3` (`FinInv/SpecCompLatForce.lean`): Proposition 4.6 (a) to (e) of T. S. Tomar, "Compact lattices of
invariant subspaces", version 3, together with the conclusion of Proposition 3.4. The level of `next_forced`
(`FinInv/CompLatForceC.lean`) is enlarged by the summand `W ⊕ W` as in `FinInv/CompLatNNext.lean`.

* `pg_nl`: part (g) passes to the larger level `W ⊕ W ⊕ E`. The compression of `B` to `E` satisfies the hypothesis for
  `E`, because the lower spaces of `E` are contained in those of the larger space, and a vector of `E` that is
  orthogonal to an upper space of `E` is orthogonal to the upper space of the larger space.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP.Base41 Classical

/-- **Part (g)** for the level with the additional summand. -/
theorem pg_nl {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
    [Fintype A] [Nonempty A] (lv : Lv (Om P)) (L : Lv (Om P')) (V : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] L.E)
    {t₁ t : ℝ} (h' : IsLevel (Sn L.S L.v t₁ t) (fun i => mk (bw t i) 0 0) (L.d + 2)) (ht : 0 < t) {ε ϖ : ℝ}
    {𝔉 : Set (Set (P' × P'))} (h : PG lv ε L V 𝔉 ϖ) : PG lv ε (nl L h') (nV lv L V h') 𝔉 ϖ := by
  intro T hT B hB hBT
  obtain ⟨B', hB'⟩ : ∃ B' : NSp (Om P') L.E →L[ℂ] NSp (Om P') L.E, B' = B := ⟨B, rfl⟩
  have hBn : ‖B'‖ ≤ 1 := hB' ▸ hB
  obtain ⟨W, h1, h2⟩ := h T hT (cpU (en (I := Om P')) B') (norm_cpU_le _ hBn) fun p hp x hx y hy => by
    rw [cpU_apply, inner_iadj]
    have h3 := hBT p hp (en x) (en_mem_bl L.lev h' ht hx) (en y) (inner_en_bl L.lev h' ht hy)
    have h4 : ‖inner ℂ (en (I := Om P') y) (B' (en x))‖ ≤ ϖ * ‖en (I := Om P') x‖ * ‖en (I := Om P') y‖ := by
      rw [hB']
      exact h3
    rwa [(en (I := Om P') (E := L.E)).norm_map, (en (I := Om P') (E := L.E)).norm_map] at h4
  refine ⟨W, h1, fun x y => ?_⟩
  have h3 := h2 x y
  rw [cpU_apply, inner_iadj, hB'] at h3
  exact h3

/-- **The additional summand**, with part (g). -/
theorem exists_isStep3 {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P']
    [Fintype P'] [Fintype A] [Nonempty A] [Nontrivial P'] (lv : Lv (Om P)) (φ : A → P' →o P) (s : Bool) {ϱ δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) {Sig : Set ℂ} {Xi : Finset ℂ} (L : Lv (Om P'))
    (V : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] L.E) {κ : Type} [Fintype κ] {r : κ → L.E} {ν : κ → ℂ}
    (a0 : lv.d < L.d) (a1 : Orthonormal ℂ r) (a2 : ∀ k, iadj V (r k) = 0) (a3 : ∀ k, ν k ∈ Sig)
    (a4 : ∀ ξ ∈ Xi, ∃ k, ν k = ξ) (a5 : ‖L.S - (cj V (bd fun _ => lv.S) + dgo r ν)‖ < δ / 2) {C : ℝ} (hC : 0 < C)
    (a6 : ∀ G : Bool × A → lv.E →L[ℂ] lv.E, (∀ i, G i ∈ lv.lev.WW 2) → ∃ q : ℂ[X], X ^ 2 ∣ q ∧ wt q ≤ C ∧
      (∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) ∧ aeval L.S q ∈ L.lev.WW 2 ∧ ‖aeval L.S q - cj V (bd G)‖ < δ / 2)
    (a7 : ∀ (x : lv.E) (L' : P'), (∃ y ∈ bl L.lev (Sel false L'),
        ‖V (cp fun i => selProj lv.lev s (φ i.2 L') x) - y‖ ≤ ϱ * ‖x‖) ∧
      ∃ y, (∀ g ∈ bl L.lev (Sel true L'), inner ℂ y g = 0) ∧
        ‖V (cp fun i => x - selProj lv.lev s (φ i.2 L') x) - y‖ ≤ ϱ * ‖x‖) {μ : ℝ} (hμ : 0 < μ)
    (a8 : Xi = ∅ → ∀ (R : ℝ) (v w : lv.E) (x y : L.E), ‖x‖ ≤ 1 / ε → ‖y‖ ≤ 1 / ε →
      ‖x - V (cp fun _ => v)‖ ≤ R → ‖y - V (cp fun _ => w)‖ ≤ R →
      (∀ a : P', (∀ g ∈ bl L.lev (Sel false a), √2 * R + ε ≤ ‖V (cp fun _ => v) - g‖) ∨
        ∀ g, (∀ u ∈ bl L.lev (Sel true a), inner ℂ g u = 0) → √2 * R + ε ≤ ‖V (cp fun _ => w) - g‖) →
      ∃ G ∈ L.lev.WW 2, μ ≤ (inner ℂ y (G x)).re)
    {𝔉 : Set (Set (P' × P'))} {ϖ : ℝ} (ag : PG lv ε L V 𝔉 ϖ) :
    ∃ (L' : Lv (Om P')) (V' : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] L'.E) (r' : κ → L'.E),
      IsStep lv φ s ϱ δ ε Sig Xi L' V' κ r' ν ∧ PG lv ε L' V' 𝔉 ϖ := by
  obtain ⟨K, hK, hK'⟩ := exists_K L.lev
  have _ : Nonempty (Om P') := ⟨⟨(⊤, ⊥), fun h => bot_ne_top (le_antisymm bot_le h)⟩⟩
  obtain ⟨Kₑ, hKₑ, hKₑ'⟩ := comm_e L.lev (lt_of_le_of_lt lv.lev.pos a0)
  obtain ⟨t₁, t, u, ht₁, c1, ht0, hT, hn, n1, n2, n3, n4, n5⟩ := exists_numbers (S := L.S) L.v L.lev.norm hδ hC.le hK
    hKₑ (show 0 < μ * ε ^ 2 / 2 by positivity) hε
  have h' := Sn_level L.lev ht₁.ne' ht0 hn
  exact ⟨nl L h', nV lv L V h', nr L h' r, isStep_nl lv φ s hδ hε L V a0 a1 a2 a3 a4 a5 hC a6 a7 hμ a8 h' ht₁ c1 ht0 hT
    hK' n1 n2 n3 n4 (hKₑ' h' ht₁ c1 ht0 hT n5), pg_nl lv L V h' ht0 ag⟩

/-- **One step**, Proposition 4.6 (a) to (e) with the conclusion of Proposition 3.4. -/
theorem next3 : stmt_next3 := by
  intro P P' A _ _ _ _ _ _ _ _ _ lv φ hb ht s ϱ δ ε hϱ hδ hε hε1 Sig hJ hSc h0S hS8 Xi hXi I J 𝔉 hF
  obtain ⟨L, V, κ, i, r, ν, a0, a1, a2, a3, a4, a5, ⟨C, hC, a6⟩, a7, a8, ϖ, hϖ, ag⟩ :=
    next_forced lv φ hb ht s hϱ (half_pos hδ) hε hε1 hJ hSc h0S hS8 Xi hXi hF
  obtain ⟨μ, hμ, a9⟩ : ∃ μ : ℝ, 0 < μ ∧ (Xi = ∅ → PD lv ε L V μ) := by
    by_cases hX : Xi = ∅
    · obtain ⟨μ, hμ, a9⟩ := a8 hX
      exact ⟨μ, hμ, fun _ => a9⟩
    · exact ⟨1, one_pos, fun h => absurd h hX⟩
  obtain ⟨L', V', r', h, hg⟩ := exists_isStep3 lv φ s hδ hε L V a0 a1 a2 a3 a4 a5 hC a6 a7 hμ a9 ag
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h
  exact ⟨L', V', κ, i, r', ν, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, ϖ, hϖ, hg⟩

end FinInv.CompLat
