import FinInv.SpaceLaw
import FinInv.CompLatKRun

/-!
# The recursion for a given sequence of lattices and maps

The recursion of `FinInv/CompLatRun.lean` and `FinInv/CompLatKRun.lean`, for a given sequence of finite lattices
`L_n = KX (V n)` with increasing maps `φ_α : L_{n+1} → L_n`, `α ∈ A_n`, that preserve `0` and `1`. The step is `next2`
(`FinInv/CompLatNNext.lean`). The statements and proofs are those of the two files, without the conditions on the
lattices `ℒ(k, N)`.

* `Sys`: the sequence of lattices and maps. `sysOf`: the sequence that belongs to a scheme and to random maps with the
  laws `b_z`.
* `St n`: a level over `L_n` and the number `λ_n`. `Sp`: the data of a step. `Run`: a sequence of states and steps.
  `exists_run`.
* `Run.tw`: the tower of `FinInv/CompLatLimit.lean`. `Run.cert'`: families of operators in `𝒥(E_n)₁` on the copies are
  approximated by polynomials in `T`. `Run.spectrum_eq`: `σ(T) = Σ`. `exists_limit`: the operator on `ℓ²`.
* `io`, `pj`: the inclusion of `E_n` into `H` and its adjoint.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Space

open Polynomial FinInv.Base0 FinInv.Q81 FinInv.CompLat ISP ISP.Base41 Classical Filter Topology

universe u

/-- A sequence of finite lattices and maps. -/
structure Sys where
  /-- The sets of the points. -/
  V : ℕ → Type
  [fin : ∀ n, Fintype (V n)]
  /-- The index sets. -/
  A : ℕ → Type
  [fA : ∀ n, Fintype (A n)]
  [nA : ∀ n, Nonempty (A n)]
  /-- The maps. -/
  φ : ∀ n, A n → KX (V (n + 1)) →o KX (V n)
  φ_bot : ∀ n α, φ n α ⊥ = ⊥
  φ_top : ∀ n α, φ n α ⊤ = ⊤

attribute [instance] Sys.fin Sys.fA Sys.nA

/-- The lattice `L_n`. -/
abbrev Sys.lat (Y : Sys) (n : ℕ) : Type := KX (Y.V n)

variable {Y : Sys}

theorem nonempty_om (Y : Sys) (n : ℕ) : Nonempty (Om (Y.lat n)) :=
  ⟨⟨(⊤, ⊥), fun h => bot_ne_top (le_antisymm bot_le h)⟩⟩

variable (Y) in
/-- A state of the recursion. -/
structure St (Sig : Set ℂ) (n : ℕ) where
  /-- The level. -/
  lv : Lv (Om (Y.lat n))
  /-- The number `λ`. -/
  lam : ℝ
  lam_pos : 0 < lam
  pow : lam ≤ (1 / 2) ^ (n + 6)
  kap : (1 + ∑ p, ‖lv.lev.pr p‖) * lam ≤ (1 / 2) ^ (n + 6)
  small : 2 * (lv.d : ℝ) * lam ≤ (((n : ℝ) + 1) ^ lv.d)⁻¹
  okC : OkC Sig n lv lam

/-- The data of a step. -/
structure Sp (Sig : Set ℂ) (ζ : ℕ → ℂ) (n : ℕ) (s : St Y Sig n) (s' : St Y Sig (n + 1)) where
  /-- The isometry of the copies. -/
  V : (PiLp 2 fun _ : Bool × Y.A n => s.lv.E) →ₗᵢ[ℂ] s'.lv.E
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
  mem : ∀ k, ν k ∈ Sig
  sub : ¬ Even n → ∃ k, ν k = ζ n
  dim : s.lv.d < s'.lv.d
  near : ‖s'.lv.S - (gm V s.lv.S + dgo r ν)‖ ≤ s.lam / 2
  half : s'.lam ≤ s.lam / 2
  lift : ∃ C : ℝ, 0 < C ∧ C * s'.lam ≤ s.lam ∧ ∀ G : Bool × Y.A n → s.lv.E →L[ℂ] s.lv.E, (∀ i, G i ∈ s.lv.lev.WW 2) →
    ∃ q : ℂ[X], Polynomial.X ^ 2 ∣ q ∧ wt q ≤ C ∧ (∀ z ∈ Sig, ‖q.eval z‖ ≤ s.lam) ∧ aeval s'.lv.S q ∈ s'.lv.lev.WW 2 ∧
      ‖aeval s'.lv.S q - cj V (bd G)‖ ≤ s.lam / 2
  proj : ∀ (x : s.lv.E) (L : Y.lat (n + 1)), (∃ y ∈ bl s'.lv.lev (Sel false L),
      ‖V (cp fun i => selProj s.lv.lev (sgn n) (Y.φ n i.2 L) x) - y‖ ≤ s.lam * ‖x‖) ∧
    ∃ y, (∀ g ∈ bl s'.lv.lev (Sel true L), inner ℂ y g = 0) ∧
      ‖V (cp fun i => x - selProj s.lv.lev (sgn n) (Y.φ n i.2 L) x) - y‖ ≤ s.lam * ‖x‖
  test : Even n → ∃ μ : ℝ, 0 < μ ∧ 4 * s'.lam ≤ μ * s.lam ^ 2 ∧ ∀ (R : ℝ) (v w : s.lv.E) (x y : s'.lv.E),
    ‖x‖ ≤ 1 / s.lam → ‖y‖ ≤ 1 / s.lam → ‖x - V (cp fun _ => v)‖ ≤ R → ‖y - V (cp fun _ => w)‖ ≤ R →
    (∀ a, (∀ g ∈ bl s'.lv.lev (Sel false a), √2 * R + s.lam ≤ ‖V (cp fun _ => v) - g‖) ∨
      ∀ g, (∀ u ∈ bl s'.lv.lev (Sel true a), inner ℂ g u = 0) → √2 * R + s.lam ≤ ‖V (cp fun _ => w) - g‖) →
    ∃ G ∈ s'.lv.lev.WW 2, μ ≤ (inner ℂ y (G x)).re
  pe : PE s.lv s.lam s'.lv V

attribute [instance] Sp.fκ

/-- **The choice of `λ_n`**, below a given bound. -/
theorem exists_state {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (n : ℕ) (lv : Lv (Om (Y.lat n))) {b : ℝ} (hb : 0 < b) :
    ∃ s : St Y Sig n, s.lv = lv ∧ s.lam ≤ b := by
  have _ := nonempty_om Y n
  obtain ⟨b₀, hb₀, h1⟩ := exists_okC hJ n lv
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
theorem exists_step {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig) (h0S : (0 : ℂ) ∈ Sig)
    (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {ζ : ℕ → ℂ} (hζ : ∀ n, ζ n ∈ Sig) (n : ℕ) (s : St Y Sig n) :
    ∃ s' : St Y Sig (n + 1), Nonempty (Sp Sig ζ n s s') := by
  have hl := s.lam_pos
  have hl1 : s.lam < 1 := lt_of_le_of_lt s.pow (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  obtain ⟨lv', V, κ, _, r, ν, a0, a1, a2, a3, a4, a5, ⟨C, hC, a6⟩, a7, a8, a9⟩ := next2 s.lv (Y.φ n) (Y.φ_bot n)
    (Y.φ_top n) (sgn n) hl (half_pos hl) hl hl1 hJ hSc h0S hS8 (if Even n then ∅ else {ζ n}) (by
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
  obtain ⟨b, hb, c1, c2, c3, -, -⟩ := exists_pos_le₅ (half_pos hl) (div_pos hl hC)
    (show 0 < μ * s.lam ^ 2 / 4 by positivity) one_pos one_pos
  obtain ⟨s', rfl, g5⟩ := exists_state hJ (n + 1) lv' hb
  refine ⟨s', ⟨{
    V := V, κ := κ ⊕ Fin m, r := r', ν := Sum.elim ν fun _ => 0, ortho := b1, range := b2, full := b3, mem := ?_,
    sub := fun hn => ?_, dim := a0, near := ?_, half := g5.trans c1, lift := ⟨C, hC, ?_, fun G hG => ?_⟩, proj := a7,
    test := fun hn => ⟨μ, hμ, ?_, hμ' hn⟩, pe := a9 }⟩⟩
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
    linarith
  · obtain ⟨q, q1, q2, q3, q4, q5⟩ := a6 G hG
    exact ⟨q, q1, q2, q3, q4, q5.le⟩
  · have h4 := g5.trans c3
    linarith

variable (Y) in
/-- A sequence of states and steps. -/
structure Run (Sig : Set ℂ) (ζ : ℕ → ℂ) where
  /-- The states. -/
  st : ∀ n, St Y Sig n
  /-- The steps. -/
  sp : ∀ n, Sp Sig ζ n (st n) (st (n + 1))
  disc : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8

/-- **The recursion.** -/
theorem exists_run {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig) (h0S : (0 : ℂ) ∈ Sig)
    (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {ζ : ℕ → ℂ} (hζ : ∀ n, ζ n ∈ Sig) : Nonempty (Run Y Sig ζ) := by
  obtain ⟨lv⟩ := exists_start (Y.lat 0)
  obtain ⟨s₀, -, -⟩ := exists_state (Y := Y) hJ 0 lv one_pos
  choose f hf using fun (n : ℕ) (s : St Y Sig n) => exists_step hJ hSc h0S hS8 hζ n s
  let st : ∀ n, St Y Sig n := fun n => Nat.rec s₀ (fun n s => f n s) n
  exact ⟨{ st := st, sp := fun n => (hf n (st n)).some, disc := hS8 }⟩

/-! ### The limit -/

variable {Sig : Set ℂ} {ζ : ℕ → ℂ}

/-- The tower of a run. -/
noncomputable def Run.tw (R : Run Y Sig ζ) : Tw Sig where
  E n := (R.st n).lv.E
  S n := (R.st n).lv.S
  d n := (R.st n).lv.d
  d_pos n := (R.st n).lv.lev.pos
  pw n := (R.st n).lv.lev.pow
  nS n := (R.st n).lv.lev.norm.le
  K n := Bool × Y.A n
  V n := (R.sp n).V
  κ n := (R.sp n).κ
  r n := (R.sp n).r
  ν n := (R.sp n).ν
  ortho n := (R.sp n).ortho
  range n := (R.sp n).range
  full n := (R.sp n).full
  mem n := (R.sp n).mem
  lam n := (R.st n).lam
  lam_pos n := (R.st n).lam_pos
  lam_zero_le := (R.st 0).pow.trans (pow_le_one₀ (by norm_num) (by norm_num))
  half n := (R.sp n).half
  near n := (R.sp n).near
  small n := (R.st n).small
  disc := R.disc

theorem Run.exists_emt (R : Run Y Sig ζ) : Nonempty (Emt R.tw ell2) := by
  refine FinInv.CompLat.exists_emt R.tw ?_ fun n => ?_
  · have h1 : Module.finrank ℂ (R.tw.E 0) = Fintype.card (Om (Y.lat 0)) * (R.st 0).lv.d := (R.st 0).lv.lev.finrank
    have _ := nonempty_om Y 0
    rw [h1]
    exact Nat.mul_pos Fintype.card_pos (R.st 0).lv.lev.pos
  · change 2 ≤ Fintype.card (Bool × Y.A n)
    rw [Fintype.card_prod, Fintype.card_bool]
    have : 0 < Fintype.card (Y.A n) := Fintype.card_pos
    omega

/-- The number `λ_n`. -/
abbrev Run.lam (R : Run Y Sig ζ) (n : ℕ) : ℝ := (R.st n).lam

theorem Run.lam_pos (R : Run Y Sig ζ) (n : ℕ) : 0 < R.lam n := (R.st n).lam_pos

theorem Run.lam_le (R : Run Y Sig ζ) (n : ℕ) : R.lam n ≤ (1 / 2) ^ n :=
  (R.st n).pow.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

theorem Run.summable_lam (R : Run Y Sig ζ) : Summable R.lam :=
  Summable.of_nonneg_of_le (fun n => (R.lam_pos n).le) R.lam_le
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

section Limit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : Run Y Sig ζ}
  (e : Emt R.tw H)

/-- Families of operators in `𝒥(E_n)₁` on the copies are approximated by polynomials in `T`. -/
theorem Run.cert' (n : ℕ) (G : Bool × Y.A n → (R.st n).lv.E →L[ℂ] (R.st n).lv.E)
    (hG : ∀ i, G i ∈ (R.st n).lv.lev.WW 2) : ∃ q : ℂ[X], Polynomial.X ^ 2 ∣ q ∧
      aeval (R.st (n + 1)).lv.S q ∈ (R.st (n + 1)).lv.lev.WW 2 ∧
      ‖aeval (R.st (n + 1)).lv.S q - cj (R.sp n).V (bd G)‖ ≤ (R.st n).lam / 2 ∧
      ‖e.hat (n + 1) (aeval (R.st (n + 1)).lv.S q) - aeval e.T q‖ ≤ 2 * (R.st n).lam := by
  obtain ⟨C, hC, h1, h2⟩ := (R.sp n).lift
  obtain ⟨q, q1, q2, q3, q4, q5⟩ := h2 G hG
  refine ⟨q, q1, q4, q5, ?_⟩
  have h3 := e.cert (n + 1) (X_pow_dvd_iff.1 q1 0 two_pos) q2 (R.st n).lam_pos.le q3
  have h4 : C * R.tw.lam (n + 1) ≤ (R.st n).lam := h1
  refine h3.trans ?_
  linarith

/-- **The spectrum** of the limit operator. -/
theorem Run.spectrum_eq (hSc : IsClosed Sig) (h0S : (0 : ℂ) ∈ Sig)
    (hζ : ∀ z ∈ Sig, ∀ ε > 0, ∀ N, ∃ m ≥ N, ¬ Even m ∧ ‖ζ m - z‖ < ε) : spectrum ℂ e.T = Sig := by
  refine e.spectrum_eq hSc h0S fun z hz ε hε N => ?_
  obtain ⟨m, hm, hm', h1⟩ := hζ z hz ε hε N
  obtain ⟨k, hk⟩ := (R.sp m).sub hm'
  refine ⟨m, hm, k, ?_⟩
  change ‖(R.sp m).ν k - z‖ < ε
  rwa [hk]

/-! ### The levels in `H` -/

/-- The inclusion of `E_n` into `E_{n+1}`. -/
noncomputable def Run.J (R : Run Y Sig ζ) (n : ℕ) : (R.st n).lv.E →ₗᵢ[ℂ] (R.st (n + 1)).lv.E := jm (R.sp n).V

/-- The inclusion of `E_n` into `H`. -/
noncomputable def io (n : ℕ) : (R.st n).lv.E →ₗᵢ[ℂ] H := e.ι n

theorem io_J (n : ℕ) (x : (R.st n).lv.E) : io e (n + 1) (R.J n x) = io e n x := e.ι_J n x

theorem exists_lift {n m : ℕ} (h : n ≤ m) (x : (R.st n).lv.E) : ∃ x' : (R.st m).lv.E, io e m x' = io e n x := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨x, rfl⟩
  | succ m h ih =>
    obtain ⟨x', hx'⟩ := ih
    exact ⟨R.J m x', (io_J e m x').trans hx'⟩

/-- The adjoint of the inclusion. -/
noncomputable def pj (n : ℕ) : H →L[ℂ] (R.st n).lv.E := e.P n

theorem inner_pj (n : ℕ) (x : (R.st n).lv.E) (y : H) : inner ℂ x (pj e n y) = inner ℂ (io e n x) y := e.inner_P n x y

theorem inner_pj' (n : ℕ) (x : (R.st n).lv.E) (y : H) : inner ℂ (pj e n y) x = inner ℂ y (io e n x) := by
  rw [← inner_conj_symm, inner_pj, inner_conj_symm]

theorem pj_io (n : ℕ) (x : (R.st n).lv.E) : pj e n (io e n x) = x := e.P_ι n x

theorem norm_pj_le (n : ℕ) (y : H) : ‖pj e n y‖ ≤ ‖y‖ := e.norm_P_le n y

theorem exists_near (x : H) {ε : ℝ} (hε : 0 < ε) (N : ℕ) : ∃ n ≥ N, ∃ y : (R.st n).lv.E, ‖io e n y - x‖ < ε := by
  obtain ⟨n, hn⟩ := e.dense x ε hε
  obtain ⟨y, hy⟩ := hn (max n N) (le_max_left _ _)
  exact ⟨max n N, le_max_right _ _, y, hy⟩

/-- `P_n P_m = P_n` for `n ≤ m`. -/
theorem pj_pj {n m : ℕ} (h : n ≤ m) (w : H) : pj e n (io e m (pj e m w)) = pj e n w := by
  refine ext_inner_left ℂ fun u => ?_
  obtain ⟨u', hu⟩ := exists_lift e h u
  rw [inner_pj, inner_pj, ← hu, (io e m).inner_map_map, inner_pj]

end Limit

/-- **The operator on `ℓ²`**: a run with its limit, and `σ(T) = Σ`. -/
theorem exists_limit (Y : Sys) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig) (hSk : IsClosed Sig)
    (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) :
    ∃ (ζ : ℕ → ℂ) (R : Run Y Sig ζ) (e : Emt R.tw ell2), spectrum ℂ e.T = Sig := by
  obtain ⟨ζ, hζ1, hζ2⟩ := FinInv.Base0.exists_points hSc.nonempty
  obtain ⟨R⟩ := exists_run (Y := Y) hJ hSc h0S hS8 hζ1
  obtain ⟨e⟩ := R.exists_emt
  exact ⟨ζ, R, e, Run.spectrum_eq e hSk h0S hζ2⟩

/-- The sequence of lattices and maps of a scheme. -/
def sysOf {X : Type u} [TopologicalSpace X] {Z : Set X} {o ω : X} (sc : Scheme X Z o ω)
    (mp : ∀ n, Maps (sc.b n)) : Sys where
  V := sc.V
  A n := (mp n).A
  φ n := (mp n).hom (sc.b_bot n) (sc.b_top n)
  φ_bot n := (mp n).hom_bot (sc.b_bot n) (sc.b_top n)
  φ_top n := (mp n).hom_top (sc.b_bot n) (sc.b_top n)

end FinInv.Space
