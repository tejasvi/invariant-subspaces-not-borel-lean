import FinInv.CompLatNonsplit
import FinInv.CompLatForceD
import FinInv.CompLatKRun

/-!
# The recursion with the condition for reflexivity

The recursion of `FinInv/CompLatRun.lean` and `FinInv/CompLatKRun.lean` with `next3` (`FinInv/CompLatForceD.lean`) in
place of `next2`, for a sequence of families `S_n` of nonsplitting sets. The result is a `Run` with additional
properties, so that all theorems on a `Run` apply to it.

* `ForceProp.mono`, `pg_mono`: the conditions for smaller numbers.
* `exists_step3`: one step. In the state `n` the number `λ_n` is so small that the hypothesis `Forcing` holds for the
  step with `η = λ_n²` and the family `S_n` (`exists_forcing`). The new number `λ_{n+1}` is at most `ϖ/16` for the
  number `ϖ` of part (g).
* `Run.Hull`, `exists_run3`, `exists_limit3`: the sequence of states and steps, and the operator on `ℓ²`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP ISP.Base41 Classical

universe u v

theorem ForceProp.mono {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] {χ : ℕ → X → ℝ} {Λ : Type v}
    {hχ : IsDetermining χ} {k : ℕ} {S : Λ → Set X} {η η' : ℝ} (h : ForceProp hχ k S η) (hη : η' ≤ η) :
    ForceProp hχ k S η' := fun ε hε h1 => h ε hε (h1.trans hη)

/-- Part (g) for a smaller number. -/
theorem pg_mono {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
    [Fintype A] [Nonempty A] {lv : Lv (Om P)} {ε : ℝ} {L₁ : Lv (Om P')}
    {V : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] L₁.E} {𝔉 : Set (Set (P' × P'))} {ϖ ϖ' : ℝ} (h : PG lv ε L₁ V 𝔉 ϖ)
    (hϖ : ϖ' ≤ ϖ) : PG lv ε L₁ V 𝔉 ϖ' := fun T hT B hB hBT => h T hT B hB fun p hp x hx y hy =>
  (hBT p hp x hx y hy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hϖ (norm_nonneg _)) (norm_nonneg _))

section Recursion

variable {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] {χ : ℕ → X → ℝ} [hχ : Fact (IsDetermining χ)]
  {Λ : ℕ → Type v} [∀ n, TopologicalSpace (Λ n)] [∀ n, CompactSpace (Λ n)] [∀ n, Nonempty (Λ n)]
  {S : ∀ n, Λ n → Set X} (hf : Flat χ) (hS : ∀ n, LowerHemi (S n)) (hns : ∀ n l, ¬ SplittingSet (S n l))
include hf hS hns

/-- **One step of the recursion**, with the additional conditions. -/
theorem exists_step3 (hX : IsCompactOrderedLattice X) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig)
    (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {ζ : ℕ → ℂ} (hζ : ∀ n, ζ n ∈ Sig) (n : ℕ) (s : St χ)
    (hs : Ok n s)
    (hsF : ForceProp hχ.out s.k (S n) s.lam) : ∃ s' : St χ, (Ok (n + 1) s' ∧ OkC Sig (n + 1) s'.lv s'.lam ∧
      ForceProp hχ.out s'.k (S (n + 1)) s'.lam) ∧ ∃ sp : Sp Sig ζ n s s', PE s.lv s.lam s'.lv sp.V ∧
        PG s.lv s.lam s'.lv sp.V (famT hχ.out s'.k s'.N (S n)) (16 * s'.lam) := by
  have _ := hX.compact
  have hl := s.lam_pos
  have hl1 : s.lam < 1 := lt_of_le_of_lt hs.pow (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have hη : 0 < s.lam ^ 2 := by positivity
  have hη1 : s.lam ^ 2 < 1 := pow_lt_one₀ hl.le hl1 two_ne_zero
  obtain ⟨k', N', h1, h2, A, _, _, t, φ, c, h3, p1, p2, p3, p4, p5⟩ :=
    step X hX χ hχ.out s.k s.N s.hk s.hN (s.lam ^ 2) hη hη1
  have hk' : 1 ≤ k' := by
    have h4 : (0 : ℝ) < k' := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast h4
  have hN' : 1 ≤ N' := by
    have h4 : (0 : ℝ) < N' := lt_of_lt_of_le (by positivity) h2
    exact_mod_cast h4
  obtain ⟨I₀, J₀, hF⟩ := hsF _ hη (pow_le_of_le_one hl.le hl1.le two_ne_zero) s.N k' N' A t φ c p3 p4 p5
  have _ : Nontrivial (FL χ k' N') := nontrivial_FL hχ.out hk' hN'
  obtain ⟨lv', V, κ, _, r, ν, a0, a1, a2, a3, a4, a5, ⟨C, hC, a6⟩, a7, a8, a9, ϖ, hϖ, a10⟩ :=
    next3 s.lv φ (fun α => (h3 α).1)
    (fun α => (h3 α).2) (sgn n) hl (half_pos hl) hl hl1 hJ hSc h0S hS8 (if Even n then ∅ else {ζ n}) (by
      intro ξ hξ
      split_ifs at hξ
      · exact absurd hξ (Finset.notMem_empty ξ)
      · rw [Finset.mem_singleton.1 hξ]
        exact hζ n) hF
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
  obtain ⟨b₁, hb₁, hb₁'⟩ := exists_okC hJ (n + 1) lv'
  obtain ⟨η₀, hη₀, hη₀'⟩ := exists_forcing hχ.out hf (hS (n + 1)) (hns (n + 1)) hk'
  obtain ⟨b₀, hb₀, d1, d2, d3, -, -⟩ := exists_pos_le₅ hb₁ hη₀ (show 0 < ϖ / 16 by positivity) one_pos one_pos
  obtain ⟨b, hb, c1, c2, c3, c4, -⟩ := exists_pos_le₅ (half_pos hl) (div_pos hl hC)
    (show 0 < μ * s.lam ^ 2 / 4 by positivity) hb₀ one_pos
  obtain ⟨lam', gap', g1, g2, g3, g4, g5, hok⟩ := exists_state (n + 1) hk' hN' lv' hb
  refine ⟨⟨k', N', hk', hN', lv', lam', gap', g1, g2, g3, g4⟩,
    ⟨hok, hb₁' lam' g1 ((g5.trans c4).trans d1), hη₀'.mono ((g5.trans c4).trans d2)⟩, {
    k_ge := h1, N_ge := h2, A := A, t := t, φ := φ, c := c, p1 := p1, p2 := p2, p3 := p3, p5 := p5, V := V,
    κ := κ ⊕ Fin m, r := r', ν := Sum.elim ν fun _ => 0, ortho := b1, range := b2, full := b3, mem := ?_,
    sub := fun hn => ?_, dim := a0, near := ?_, half := g5.trans c1, lift := ⟨C, hC, ?_, fun G hG => ?_⟩, proj := a7,
    test := fun hn => ⟨μ, hμ, ?_, hμ' hn⟩ }, a9, pg_mono (ϖ := ϖ) a10 ?_⟩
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
  · have h4 := (g5.trans c4).trans d3
    change 16 * lam' ≤ ϖ
    linarith

omit hf hS hns in
/-- The additional properties of a run. -/
structure Run.Hull {Sig : Set ℂ} {ζ : ℕ → ℂ} (R : Run χ Sig ζ) (S : ∀ n, Λ n → Set X) : Prop where
  good : R.Good
  pg : ∀ n, PG (R.st n).lv (R.st n).lam (R.st (n + 1)).lv (R.sp n).V
    (famT hχ.out (R.st (n + 1)).k (R.st (n + 1)).N (S n)) (16 * (R.st (n + 1)).lam)

/-- **The recursion.** -/
theorem exists_run3 (hX : IsCompactOrderedLattice X) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig)
    (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {ζ : ℕ → ℂ} (hζ : ∀ n, ζ n ∈ Sig) :
    ∃ R : Run χ Sig ζ, R.Hull S := by
  have _ := hX.compact
  obtain ⟨lv⟩ := exists_start (FL χ 1 1)
  obtain ⟨η₀, hη₀, hη₀'⟩ := exists_forcing hχ.out hf (hS 0) (hns 0) (le_refl 1)
  obtain ⟨lam, gap, h1, h2, h3, h4, h6, h5⟩ := exists_state (χ := χ) 0 le_rfl le_rfl lv hη₀
  choose f hf1 g hf2 hf3 using fun (n : ℕ) (s : {s : St χ // Ok n s ∧ ForceProp hχ.out s.k (S n) s.lam}) =>
    exists_step3 hf hS hns hX hJ hSc h0S hS8 hζ n s.1 s.2.1 s.2.2
  let st : ∀ n, {s : St χ // Ok n s ∧ ForceProp hχ.out s.k (S n) s.lam} := fun n =>
    Nat.rec ⟨_, h5, hη₀'.mono h6⟩ (fun n s => ⟨f n s, (hf1 n s).1, (hf1 n s).2.2⟩) n
  exact ⟨{ st := fun n => (st n).1, ok := fun n => (st n).2.1, sp := fun n => g n (st n), disc := hS8 },
    ⟨⟨fun n => (hf1 n (st n)).2.1, fun n => hf2 n (st n)⟩, fun n => hf3 n (st n)⟩⟩

/-- **The operator on `ℓ²`.** -/
theorem exists_limit3 (hX : IsCompactOrderedLattice X) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig)
    (hSk : IsClosed Sig) (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) :
    ∃ (ζ : ℕ → ℂ) (R : Run χ Sig ζ) (e : Emt R.tw ell2), R.Hull S ∧ spectrum ℂ e.T = Sig := by
  obtain ⟨ζ, hζ1, hζ2⟩ := exists_points hSc.nonempty
  obtain ⟨R, hR⟩ := exists_run3 hf hS hns hX hJ hSc h0S hS8 hζ1
  obtain ⟨e⟩ := R.exists_emt
  exact ⟨ζ, R, e, hR, Run.spectrum_eq e hSk h0S hζ2⟩

end Recursion

end FinInv.CompLat
