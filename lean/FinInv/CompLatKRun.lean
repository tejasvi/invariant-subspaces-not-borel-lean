import FinInv.CompLatKLevel
import FinInv.CompLatNNext

/-!
# The recursion with the part on commuting operators

The recursion of `FinInv/CompLatRun.lean` with `next2` (`FinInv/CompLatNNext.lean`) in place of `next`. The result is a
`Run` with two additional properties, so that all theorems on a `Run` apply to it.

* `exists_step2`: one step. For the new level `λ` also satisfies the conditions `OkC` of `FinInv/CompLatKLevel.lean`,
  and part (e) of Proposition 4.6 (`PE`) holds with `ε = λ_n`.
* `exists_run2`, `exists_limit2`: the sequence of states and steps, and the operator on `ℓ²` with `σ(T) = Σ`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP ISP.Base41 Classical

universe u

section Recursion

variable {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] {χ : ℕ → X → ℝ} [hχ : Fact (IsDetermining χ)]

/-- **One step of the recursion**, with the additional conditions. -/
theorem exists_step2 (hX : IsCompactOrderedLattice X) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig)
    (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {ζ : ℕ → ℂ} (hζ : ∀ n, ζ n ∈ Sig) (n : ℕ) (s : St χ)
    (hs : Ok n s) : ∃ s' : St χ, (Ok (n + 1) s' ∧ OkC Sig (n + 1) s'.lv s'.lam) ∧
      ∃ sp : Sp Sig ζ n s s', PE s.lv s.lam s'.lv sp.V := by
  have hl := s.lam_pos
  have hl1 : s.lam < 1 := lt_of_le_of_lt hs.pow (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have hη : 0 < s.lam ^ 2 := by positivity
  have hη1 : s.lam ^ 2 < 1 := pow_lt_one₀ hl.le hl1 two_ne_zero
  obtain ⟨k', N', h1, h2, A, _, _, t, φ, c, h3, p1, p2, p3, -, p5⟩ :=
    step X hX χ hχ.out s.k s.N s.hk s.hN (s.lam ^ 2) hη hη1
  have hk' : 1 ≤ k' := by
    have h4 : (0 : ℝ) < k' := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast h4
  have hN' : 1 ≤ N' := by
    have h4 : (0 : ℝ) < N' := lt_of_lt_of_le (by positivity) h2
    exact_mod_cast h4
  have _ : Nontrivial (FL χ k' N') := nontrivial_FL hχ.out hk' hN'
  obtain ⟨lv', V, κ, _, r, ν, a0, a1, a2, a3, a4, a5, ⟨C, hC, a6⟩, a7, a8, a9⟩ := next2 s.lv φ (fun α => (h3 α).1)
    (fun α => (h3 α).2) (sgn n) hl (half_pos hl) hl hl1 hJ hSc h0S hS8 (if Even n then ∅ else {ζ n}) (by
      intro ξ hξ
      split_ifs at hξ
      · exact absurd hξ (Finset.notMem_empty ξ)
      · rw [Finset.mem_singleton.1 hξ]
        exact hζ n)
  obtain ⟨m, r', b1, b2, -, b3, b4⟩ := exists_full a1 a2 ν
  -- the constant of part (d)
  obtain ⟨μ, hμ, hμ'⟩ : ∃ μ : ℝ, 0 < μ ∧ (Even n → ∀ (R : ℝ) (v w : s.lv.E) (x y : lv'.E), ‖x‖ ≤ 1 / s.lam →
      ‖y‖ ≤ 1 / s.lam → ‖x - V (cp fun _ => v)‖ ≤ R → ‖y - V (cp fun _ => w)‖ ≤ R →
      (∀ a, (∀ g ∈ bl lv'.lev (Sel false a), √2 * R + s.lam ≤ ‖V (cp fun _ => v) - g‖) ∨
        ∀ g, (∀ u ∈ bl lv'.lev (Sel true a), inner ℂ g u = 0) → √2 * R + s.lam ≤ ‖V (cp fun _ => w) - g‖) →
      ∃ G ∈ lv'.lev.WW 2, μ ≤ (inner ℂ y (G x)).re) := by
    by_cases hn : Even n
    · obtain ⟨μ, hμ, h4⟩ := a8 (ite_eq_left hn)
      exact ⟨μ, hμ, fun _ => h4⟩
    · exact ⟨1, one_pos, fun h => absurd h hn⟩
  have _ : Nonempty (Om (FL χ k' N')) := ⟨⟨(⊤, ⊥), fun h => bot_ne_top (le_antisymm bot_le h)⟩⟩
  obtain ⟨b₀, hb₀, hb₀'⟩ := exists_okC hJ (n + 1) lv'
  obtain ⟨b, hb, c1, c2, c3, c4, -⟩ := exists_pos_le₅ (half_pos hl) (div_pos hl hC)
    (show 0 < μ * s.lam ^ 2 / 4 by positivity) hb₀ one_pos
  obtain ⟨lam', gap', g1, g2, g3, g4, g5, hok⟩ := exists_state (n + 1) hk' hN' lv' hb
  refine ⟨⟨k', N', hk', hN', lv', lam', gap', g1, g2, g3, g4⟩, ⟨hok, hb₀' lam' g1 (g5.trans c4)⟩, {
    k_ge := h1, N_ge := h2, A := A, t := t, φ := φ, c := c, p1 := p1, p2 := p2, p3 := p3, p5 := p5, V := V,
    κ := κ ⊕ Fin m, r := r', ν := Sum.elim ν fun _ => 0, ortho := b1, range := b2, full := b3, mem := ?_,
    sub := fun hn => ?_, dim := a0, near := ?_, half := g5.trans c1, lift := ⟨C, hC, ?_, fun G hG => ?_⟩, proj := a7,
    test := fun hn => ⟨μ, hμ, ?_, hμ' hn⟩ }, a9⟩
  · rintro (k | i)
    · exact a3 k
    · exact h0S
  · obtain ⟨k, hk⟩ := a4 (ζ n) (by
      rw [ite_eq_right hn]
      exact Finset.mem_singleton_self _)
    exact ⟨Sum.inl k, hk⟩
  · rw [b4]
    exact a5.le
  · have h4 := g5.trans c2
    rw [le_div_iff₀ hC] at h4
    change C * lam' ≤ s.lam
    linarith
  · obtain ⟨q, q1, q2, q3, q4, q5⟩ := a6 G hG
    exact ⟨q, q1, q2, q3, q4, q5.le⟩
  · have h4 := g5.trans c3
    change 4 * lam' ≤ μ * s.lam ^ 2
    linarith

/-- The additional properties of a run. -/
structure Run.Good {Sig : Set ℂ} {ζ : ℕ → ℂ} (R : Run χ Sig ζ) : Prop where
  okC : ∀ n, OkC Sig (n + 1) (R.st (n + 1)).lv (R.st (n + 1)).lam
  pe : ∀ n, PE (R.st n).lv (R.st n).lam (R.st (n + 1)).lv (R.sp n).V

/-- **The recursion.** -/
theorem exists_run2 (hX : IsCompactOrderedLattice X) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig)
    (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {ζ : ℕ → ℂ} (hζ : ∀ n, ζ n ∈ Sig) :
    ∃ R : Run χ Sig ζ, R.Good := by
  obtain ⟨lv⟩ := exists_start (FL χ 1 1)
  obtain ⟨lam, gap, h1, h2, h3, h4, -, h5⟩ := exists_state (χ := χ) 0 le_rfl le_rfl lv one_pos
  choose f hf1 g hf2 using fun (n : ℕ) (s : {s : St χ // Ok n s}) =>
    exists_step2 hX hJ hSc h0S hS8 hζ n s.1 s.2
  let st : ∀ n, {s : St χ // Ok n s} := fun n => Nat.rec ⟨_, h5⟩ (fun n s => ⟨f n s, (hf1 n s).1⟩) n
  exact ⟨{ st := fun n => (st n).1, ok := fun n => (st n).2, sp := fun n => g n (st n), disc := hS8 },
    ⟨fun n => (hf1 n (st n)).2, fun n => hf2 n (st n)⟩⟩

/-- **The operator on `ℓ²`.** -/
theorem exists_limit2 (hX : IsCompactOrderedLattice X) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig)
    (hSk : IsClosed Sig) (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) :
    ∃ (ζ : ℕ → ℂ) (R : Run χ Sig ζ) (e : Emt R.tw ell2), R.Good ∧ spectrum ℂ e.T = Sig := by
  obtain ⟨ζ, hζ1, hζ2⟩ := exists_points hSc.nonempty
  obtain ⟨R, hR⟩ := exists_run2 (χ := χ) hX hJ hSc h0S hS8 hζ1
  obtain ⟨e⟩ := R.exists_emt
  exact ⟨ζ, R, e, hR, Run.spectrum_eq e hSk h0S hζ2⟩

end Recursion

end FinInv.CompLat
