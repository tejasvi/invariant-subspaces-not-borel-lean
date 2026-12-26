import FinInv.SpaceFRun
import FinInv.TreeEmb

/-!
# A step of the recursion between two finite lattices, with all its properties

The step of `FinInv/SpaceFam.lean` (`next4`) is stated for arbitrary finite lattices `P`, `P'` and increasing maps
`φ_α : P' → P` that preserve `0` and `1`. In `FinInv/SpaceFRun.lean` it is used for a sequence of lattices and maps.
Here one step is considered for itself, and the maps are a parameter. So the type of the states does not depend on the
maps, and the recursion can be made for many sequences of maps at the same time. The spectrum is `{0}`. The proofs are
those of `FinInv/SpaceRun.lean` and `FinInv/SpaceFRun.lean`, and the credits are given there.

* `LSt P n`: a state at the time `n`: a level over `P` and the number `λ`.
* `LSp φ 𝔉 n s s'`: the state `s'` is obtained from `s` by a step with the maps `φ`. Besides the properties that are
  used for a run in the sense of `FinInv/GenRun.lean` this contains part (e) of the step (`pe`), which is used for the
  commutant, and part (g) (`pg`) for a family `𝔉` of sets of pairs, with `128 λ' ≤ ϖ²`.
* `exists_lstate`, `exists_lstep`: a state with `λ` below a given bound, and a step for every family with the property
  `Forcing`.
* `LQ P n`: a state with the data for the embedding into `ℓ²` (`EmbD`, `FinInv/TreeEmb.lean`). `LStep φ 𝔉 n q q'`: a
  step for which these data are related by `EStep`. `exists_lqstep`, `exists_lqfirst`: existence.
-/

set_option linter.unusedSectionVars false

namespace FinInv.TreeL

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Space FinInv.Tree Classical Polynomial

/-- A state of the recursion. -/
structure LSt (P : Type) [Lattice P] [BoundedOrder P] [Fintype P] (n : ℕ) where
  /-- The level. -/
  lv : Lv (Om P)
  /-- The number `λ`. -/
  lam : ℝ
  lam_pos : 0 < lam
  pow : lam ≤ (1 / 2) ^ (n + 6)
  kap : (1 + ∑ p, ‖lv.lev.pr p‖) * lam ≤ (1 / 2) ^ (n + 6)
  small : 2 * (lv.d : ℝ) * lam ≤ (((n : ℝ) + 1) ^ lv.d)⁻¹
  okC : OkC {0} n lv lam

section Step

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] [Nonempty A]

/-- The data of a step. -/
structure LSp (φ : A → P' →o P) (𝔉 : Set (Set (P' × P'))) (n : ℕ) (s : LSt P n) (s' : LSt P' (n + 1)) where
  /-- The isometry of the copies. -/
  V : (PiLp 2 fun _ : Bool × A => s.lv.E) →ₗᵢ[ℂ] s'.lv.E
  /-- The index set of the diagonal part. -/
  κ : Type
  [fκ : Fintype κ]
  /-- The vectors of the diagonal part. -/
  r : κ → s'.lv.E
  /-- The entries of the diagonal part. -/
  ν : κ → ℂ
  ortho : Orthonormal ℂ r
  range : ∀ k, iadj V (r k) = 0
  full : Full V r
  mem : ∀ k, ν k ∈ ({0} : Set ℂ)
  sub : ¬ Even n → Nonempty κ
  dim : s.lv.d < s'.lv.d
  near : ‖s'.lv.S - (gm V s.lv.S + dgo r ν)‖ ≤ s.lam / 2
  half : s'.lam ≤ s.lam / 2
  lift : ∃ C : ℝ, 0 < C ∧ C * s'.lam ≤ s.lam ∧ ∀ G : Bool × A → s.lv.E →L[ℂ] s.lv.E, (∀ i, G i ∈ s.lv.lev.WW 2) →
    ∃ q : ℂ[X], Polynomial.X ^ 2 ∣ q ∧ wt q ≤ C ∧ (∀ z ∈ ({0} : Set ℂ), ‖q.eval z‖ ≤ s.lam) ∧
      aeval s'.lv.S q ∈ s'.lv.lev.WW 2 ∧ ‖aeval s'.lv.S q - cj V (bd G)‖ ≤ s.lam / 2
  test : Even n → ∃ μ : ℝ, 0 < μ ∧ 4 * s'.lam ≤ μ * s.lam ^ 2 ∧ ∀ (R : ℝ) (v w : s.lv.E) (x y : s'.lv.E),
    ‖x‖ ≤ 1 / s.lam → ‖y‖ ≤ 1 / s.lam → ‖x - V (cp fun _ => v)‖ ≤ R → ‖y - V (cp fun _ => w)‖ ≤ R →
    (∀ a, (∀ g ∈ bl s'.lv.lev (Sel false a), √2 * R + s.lam ≤ ‖V (cp fun _ => v) - g‖) ∨
      ∀ g, (∀ u ∈ bl s'.lv.lev (Sel true a), inner ℂ g u = 0) → √2 * R + s.lam ≤ ‖V (cp fun _ => w) - g‖) →
    ∃ G ∈ s'.lv.lev.WW 2, μ ≤ (inner ℂ y (G x)).re
  fam : PF s.lv φ (sgn n) s.lam s'.lv V
  pe : PE s.lv s.lam s'.lv V
  pg : ∃ ϖ : ℝ, 0 < ϖ ∧ PG s.lv s.lam s'.lv V 𝔉 ϖ ∧ 128 * s'.lam ≤ ϖ ^ 2

attribute [instance] LSp.fκ

theorem nonempty_lom (P : Type) [Lattice P] [BoundedOrder P] [Nontrivial P] : Nonempty (Om P) :=
  ⟨⟨(⊤, ⊥), fun h => bot_ne_top (le_antisymm bot_le h)⟩⟩

theorem smallPoly_nil : SmallPoly {0} 0 := fun m ε hε p hp => ⟨p, by rw [sub_self]; exact dvd_zero _, fun z hz => by
  rw [show z = 0 from hz, hp, norm_zero]
  exact hε.le⟩

theorem norm_nil_le : ∀ z ∈ ({0} : Set ℂ), ‖z‖ ≤ 1 / 8 := fun z hz => by
  rw [show z = 0 from hz, norm_zero]
  norm_num

/-- **The choice of `λ`**, below a given bound. -/
theorem exists_lstate [Nontrivial P] (n : ℕ) (lv : Lv (Om P)) {b : ℝ} (hb : 0 < b) :
    ∃ s : LSt P n, s.lv = lv ∧ s.lam ≤ b := by
  have _ := nonempty_lom P
  obtain ⟨b₀, hb₀, h1⟩ := exists_okC smallPoly_nil n lv
  have hK : 0 ≤ ∑ p, ‖lv.lev.pr p‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hd : (0 : ℝ) < lv.d := by exact_mod_cast lv.lev.pos
  have h2n : (0 : ℝ) < (1 / 2) ^ (n + 6) := by positivity
  have hnd : (0 : ℝ) < ((n : ℝ) + 1) ^ lv.d := by positivity
  obtain ⟨x, hx, x1, x2, x3, x4, x5⟩ := exists_pos_le₅ hb h2n hb₀
    (show 0 < (1 / 2) ^ (n + 6) / (1 + ∑ p, ‖lv.lev.pr p‖) by positivity)
    (show 0 < (((n : ℝ) + 1) ^ lv.d)⁻¹ / (2 * lv.d) by positivity)
  refine ⟨⟨lv, x, hx, x2, ?_, ?_, h1 x hx x3⟩, rfl, x1⟩
  · rw [le_div_iff₀ (by positivity)] at x4
    linarith
  · rw [le_div_iff₀ (by positivity)] at x5
    linarith

/-- **One step of the recursion.** -/
theorem exists_lstep [Nontrivial P'] (φ : A → P' →o P) (h0 : ∀ α, φ α ⊥ = ⊥) (h1 : ∀ α, φ α ⊤ = ⊤)
    {I J : ℕ → Set P'} {𝔉 : Set (Set (P' × P'))} (hF : Forcing φ I J 𝔉) (n : ℕ) (s : LSt P n) :
    ∃ s' : LSt P' (n + 1), Nonempty (LSp φ 𝔉 n s s') := by
  have hl := s.lam_pos
  have hl1 : s.lam < 1 := lt_of_le_of_lt s.pow (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have h0S : (0 : ℂ) ∈ ({0} : Set ℂ) := rfl
  obtain ⟨lv', V, κ, _, r, ν, ⟨a0, a1, a2, a3, a4, a5, ⟨C, hC, a6⟩, -, a8, a9⟩, af, ϖ, hϖ, a10⟩ :=
    next4 s.lv φ h0 h1 (sgn n) hl (half_pos hl) hl hl1 smallPoly_nil isConnected_singleton h0S norm_nil_le
      (if Even n then ∅ else {0}) (by
      intro ξ hξ
      split_ifs at hξ
      · exact absurd hξ (Finset.notMem_empty ξ)
      · exact Finset.mem_singleton.1 hξ) hF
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
  obtain ⟨b, hb, c1, c2, c3, c4, -⟩ := exists_pos_le₅ (half_pos hl) (div_pos hl hC)
    (show 0 < μ * s.lam ^ 2 / 4 by positivity) (show 0 < ϖ ^ 2 / 128 by positivity) one_pos
  obtain ⟨s', rfl, g5⟩ := exists_lstate (n + 1) lv' hb
  refine ⟨s', ⟨⟨V, κ ⊕ Fin m, r', Sum.elim ν fun _ => 0, b1, b2, b3, ?_, fun hn => ?_, a0, ?_, g5.trans c1,
    ⟨C, hC, ?_, fun G hG => ?_⟩, fun hn => ⟨μ, hμ, ?_, hμ' hn⟩, af, a9, ⟨ϖ, hϖ, a10, ?_⟩⟩⟩⟩
  · rintro (k | i)
    · exact a3 k
    · exact h0S
  · obtain ⟨k, -⟩ := a4 0 (by
      rw [ite_eq_right hn]
      exact Finset.mem_singleton_self _)
    exact ⟨Sum.inl k⟩
  · rw [b4]
    exact a5.le
  · have h4 := g5.trans c2
    rw [le_div_iff₀ hC] at h4
    linarith
  · obtain ⟨q, q1, q2, q3, q4, q5⟩ := a6 G hG
    exact ⟨q, q1, q2, q3, q4, q5.le⟩
  · have h4 := g5.trans c3
    linarith
  · linarith [g5.trans c4]

/-! ### The data for the embedding -/

/-- A state with the data for the embedding into `ℓ²`. -/
structure LQ (P : Type) [Lattice P] [BoundedOrder P] [Fintype P] (n : ℕ) where
  /-- The level and the number `λ`. -/
  st : LSt P n
  /-- The data for the embedding. -/
  d : EmbD st.lv.E

/-- A step with all its properties. -/
def LStep (φ : A → P' →o P) (𝔉 : Set (Set (P' × P'))) (n : ℕ) (q : LQ P n) (q' : LQ P' (n + 1)) : Prop :=
  ∃ sp : LSp φ 𝔉 n q.st q'.st, EStep sp.V sp.r q.d q'.d

/-- **A step exists.** -/
theorem exists_lqstep [Nontrivial P'] (φ : A → P' →o P) (h0 : ∀ α, φ α ⊥ = ⊥) (h1 : ∀ α, φ α ⊤ = ⊤)
    {I J : ℕ → Set P'} {𝔉 : Set (Set (P' × P'))} (hF : Forcing φ I J 𝔉) (n : ℕ) (q : LQ P n) :
    ∃ q' : LQ P' (n + 1), LStep φ 𝔉 n q q' := by
  obtain ⟨s', ⟨sp⟩⟩ := exists_lstep φ h0 h1 hF n q.st
  obtain ⟨d', hd'⟩ := exists_emb_step sp.ortho sp.range sp.full q.d
  exact ⟨⟨s', d'⟩, sp, hd'⟩

/-- **A first state exists.** -/
theorem exists_lqfirst (P : Type) [Lattice P] [BoundedOrder P] [Fintype P] [Nontrivial P] : Nonempty (LQ P 0) := by
  obtain ⟨lv⟩ := exists_start P
  obtain ⟨s, -, -⟩ := exists_lstate 0 lv one_pos
  have hpos : 0 < Module.finrank ℂ s.lv.E := by
    have h1 : Module.finrank ℂ s.lv.E = Fintype.card (Om P) * s.lv.d := s.lv.lev.finrank
    have _ := nonempty_lom P
    rw [h1]
    exact Nat.mul_pos Fintype.card_pos s.lv.lev.pos
  obtain ⟨d, -⟩ := exists_emb_start hpos
  exact ⟨⟨s, d⟩⟩

end Step

end FinInv.TreeL
