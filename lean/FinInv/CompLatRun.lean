import FinInv.CompLatLimit
import FinInv.CompLatStep
import FinInv.Base0I

/-!
# The recursion

`X` is a compact ordered lattice, `χ_i` are functions that determine its order, and `Σ` is a set in normal position.
This file contains the recursion in Section 5 of T. S. Tomar, "Compact lattices of invariant subspaces", version 3, with
one sequence of numbers `λ_n` in place of the numbers `Λ_n`, `δ_n`, `ε_n`, `ϱ_n` and `η_n` of the paper: in the step
from `n` to `n + 1` one takes `δ = λ_n / 2`, `ε = ϱ = λ_n` and `η = λ_n²`. The paper follows H. Liu and Q. Guo and T. S.
Tomar, "Continuous lattices of invariant subspaces", for the recursion, and W. Yuan and Z. Ren for the choice of the
constants in (5.2) and (5.3).

* `instFintypeFL`: one instance of `Fintype` for the lattices `ℒ(k, N)`. The types of the levels depend on it.
* `exists_gap`: (5.3). The projection of a vector of a block that does not belong to the lower or upper space of `a`
  onto this space has norm at most `(1 - g)` times the norm of the vector, with `g > 0`.
* `St`: the state of the recursion: a level over `ℒ(k, N)` and the numbers `λ` and `g`. `Ok n s`: the conditions on
  `λ_n` that depend only on the level.
* `Sp ζ n s s'`: the data of the step: the maps and points of Proposition 2.2 with (P1), (P2), (P3) and (P5), the
  isometry of the copies and (a) to (d) of Proposition 4.6. The sign is `-` for even and `+` for odd `n`. For even `n`
  part (d) holds, for odd `n` the number `ζ_n` is an eigenvalue of the diagonal part. The conditions `half`, `lift` and
  `test` say that `λ_{n+1}` is small in comparison with the constants of this step.
* `Run`, `exists_run`: a sequence of states and steps.
* `Run.tw`: the tower of `FinInv/CompLatLimit.lean`. `Run.cert'`: Lemma 5.1 for the polynomials of the step `n`.
* `exists_limit`: the operator `T` on `ℓ²` with `σ(T) = Σ`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP ISP.Base41 Classical

universe u

/-! ### The gap -/

section Gap

variable {P : Type} [Lattice P] [BoundedOrder P] [Fintype P] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ} (h : IsLevel S v d)

theorem norm_selProj_lt {s : Bool} {a : P} {p : Om P} (hp : ¬ Sel s a p) {x : E} (hx : h.pr p x = x) (hx0 : x ≠ 0) :
    ‖selProj h s a x‖ < ‖x‖ := by
  refine lt_of_le_of_ne (norm_selProj_le h a x) fun h1 => hx0 ?_
  have h2 : inner ℂ (x - selProj h s a x) (selProj h s a x) = 0 := inner_sub_selProj h (selProj_mem h a x)
  have h3 := norm_add_sq (𝕜 := ℂ) (x - selProj h s a x) (selProj h s a x)
  rw [h2, map_zero, sub_add_cancel, h1] at h3
  have h4 : ‖x - selProj h s a x‖ = 0 := by
    have h5 : ‖x - selProj h s a x‖ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 h5
  have h5 : x ∈ bl h (Sel s a) := by
    rw [sub_eq_zero.1 (norm_eq_zero.1 h4)]
    exact selProj_mem h a x
  rw [← hx]
  exact h5 p hp

theorem exists_gap_one (s : Bool) (a : P) (p : Om P) : ∃ g : ℝ, 0 < g ∧
    (¬ Sel s a p → ∀ x, h.pr p x = x → ‖selProj h s a x‖ ≤ (1 - g) * ‖x‖) := by
  by_cases hp : Sel s a p
  · exact ⟨1, one_pos, fun h1 => absurd hp h1⟩
  let T : Set E := {x | h.pr p x = x} ∩ Metric.sphere 0 1
  have hT : IsCompact T := (isCompact_sphere 0 1).inter_left (isClosed_eq (h.pr p).continuous continuous_id)
  have hscale : ∀ {c : ℝ}, (∀ x ∈ T, ‖selProj h s a x‖ ≤ c) → ∀ x, h.pr p x = x → ‖selProj h s a x‖ ≤ c * ‖x‖ := by
    intro c hc x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [map_zero, norm_zero, mul_zero]
    have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have h1 : ‖(((‖x‖⁻¹ : ℝ) : ℂ))‖ = ‖x‖⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 := hc (((‖x‖⁻¹ : ℝ) : ℂ) • x) ⟨by
      change h.pr p _ = _
      rw [map_smul, hx], by rw [mem_sphere_zero_iff_norm, norm_smul, h1, inv_mul_cancel₀ h0.ne']⟩
    rw [map_smul, norm_smul, h1, inv_mul_le_iff₀ h0] at h2
    linarith
  rcases T.eq_empty_or_nonempty with hT0 | hT0
  · refine ⟨1, one_pos, fun _ => hscale fun x hx => ?_⟩
    rw [hT0] at hx
    exact absurd hx (Set.notMem_empty x)
  · obtain ⟨x₀, hx₀, hmax⟩ := hT.exists_isMaxOn hT0 (selProj h s a).continuous.norm.continuousOn
    have h1 : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.1 hx₀.2
    have h2 := norm_selProj_lt h hp hx₀.1 fun h3 => by rw [h3, norm_zero] at h1; exact zero_ne_one h1
    refine ⟨1 - ‖selProj h s a x₀‖, by linarith, fun _ => ?_⟩
    rw [sub_sub_cancel]
    exact hscale fun x hx => hmax hx

/-- **(5.3).** -/
theorem exists_gap : ∃ g : ℝ, 0 < g ∧ ∀ (s : Bool) (a : P) (p : Om P), ¬ Sel s a p → ∀ x, h.pr p x = x →
    ‖selProj h s a x‖ ≤ (1 - g) * ‖x‖ := by
  choose g hg hg' using fun i : Bool × P × Om P => exists_gap_one h i.1 i.2.1 i.2.2
  have h1 : 0 ≤ ∑ i, (g i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hg i)).le
  refine ⟨(1 + ∑ i, (g i)⁻¹)⁻¹, by positivity, fun s a p hp x hx => (hg' (s, a, p) hp x hx).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ 1) (norm_nonneg x)
  refine inv_le_of_inv_le₀ (hg _) ?_
  have h2 := Finset.single_le_sum (f := fun i => (g i)⁻¹) (fun i _ => (inv_pos.2 (hg i)).le) (Finset.mem_univ (s, a, p))
  linarith

end Gap

/-! ### The states and the steps -/

section Recursion

variable {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] {χ : ℕ → X → ℝ}

/-- One instance for all lattices `ℒ(k, N)`. -/
noncomputable instance instFintypeFL [h : Fact (IsDetermining χ)] (k N : ℕ) : Fintype (FL χ k N) :=
  @Fintype.ofFinite _ (finite_FL h.out)

variable [hχ : Fact (IsDetermining χ)]

variable (χ) in
/-- A state of the recursion. -/
structure St where
  /-- The number of the functions. -/
  k : ℕ
  /-- The number of the steps of the grid. -/
  N : ℕ
  hk : 1 ≤ k
  hN : 1 ≤ N
  /-- The level. -/
  lv : Lv (Om (FL χ k N))
  /-- The number `λ`. -/
  lam : ℝ
  /-- The number `g`. -/
  gap : ℝ
  lam_pos : 0 < lam
  gap_pos : 0 < gap
  gap_le : ∀ (s : Bool) (a : FL χ k N) (p : Om (FL χ k N)), ¬ Sel s a p → ∀ x, lv.lev.pr p x = x →
    ‖selProj lv.lev s a x‖ ≤ (1 - gap) * ‖x‖
  lam_gap : 24 * lam ≤ gap

/-- The conditions on `λ_n` that depend only on the level. -/
structure Ok (n : ℕ) (s : St χ) : Prop where
  pow : s.lam ≤ (1 / 2) ^ (n + 6)
  kap : (1 + ∑ p, ‖s.lv.lev.pr p‖) * s.lam ≤ (1 / 2) ^ (n + 6)
  small : 2 * (s.lv.d : ℝ) * s.lam ≤ (((n : ℝ) + 1) ^ s.lv.d)⁻¹

/-- The sign of the step `n`: `-` for even `n`, `+` for odd `n`. -/
def sgn (n : ℕ) : Bool := decide (¬ Even n)

/-- The data of a step. -/
structure Sp (Sig : Set ℂ) (ζ : ℕ → ℂ) (n : ℕ) (s s' : St χ) where
  k_ge : 1 / s.lam ^ 2 ≤ s'.k
  N_ge : 1 / s.lam ^ 2 ≤ s'.N
  /-- The index set `𝒜`. -/
  A : Type
  [fA : Fintype A]
  [nA : Nonempty A]
  /-- The shifts. -/
  t : A → Shift
  /-- The increasing maps. -/
  φ : A → FL χ s'.k s'.N →o FL χ s.k s.N
  /-- The points. -/
  c : FL χ s'.k s'.N → A → X
  p1 : ∀ z σ, ({α | φ α (pt χ s'.k s'.N σ z) ≠ pt χ s.k s.N (t α) z}.ncard : ℝ) ≤ s.lam ^ 2 * Fintype.card A
  p2 : ∀ L, ({α | φ α L ≠ pt χ s.k s.N (t α) (c L α)}.ncard : ℝ) ≤ s.lam ^ 2 * Fintype.card A
  p3 : ∀ L z σ, (L ≤ pt χ s'.k s'.N σ z → ∀ α, Below χ (s.lam ^ 2) (c L α) z) ∧
    (pt χ s'.k s'.N σ z ≤ L → ∀ α, Below χ (s.lam ^ 2) z (c L α))
  p5 : ∀ a b σ σ', pt χ s'.k s'.N σ a ≤ pt χ s'.k s'.N σ' b → Below χ (s.lam ^ 2) a b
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
  mem : ∀ k, ν k ∈ Sig
  sub : ¬ Even n → ∃ k, ν k = ζ n
  dim : s.lv.d < s'.lv.d
  near : ‖s'.lv.S - (gm V s.lv.S + dgo r ν)‖ ≤ s.lam / 2
  half : s'.lam ≤ s.lam / 2
  lift : ∃ C : ℝ, 0 < C ∧ C * s'.lam ≤ s.lam ∧ ∀ G : Bool × A → s.lv.E →L[ℂ] s.lv.E, (∀ i, G i ∈ s.lv.lev.WW 2) →
    ∃ q : ℂ[X], Polynomial.X ^ 2 ∣ q ∧ wt q ≤ C ∧ (∀ z ∈ Sig, ‖q.eval z‖ ≤ s.lam) ∧ aeval s'.lv.S q ∈ s'.lv.lev.WW 2 ∧
      ‖aeval s'.lv.S q - cj V (bd G)‖ ≤ s.lam / 2
  proj : ∀ (x : s.lv.E) (L : FL χ s'.k s'.N), (∃ y ∈ bl s'.lv.lev (Sel false L),
      ‖V (cp fun i => selProj s.lv.lev (sgn n) (φ i.2 L) x) - y‖ ≤ s.lam * ‖x‖) ∧
    ∃ y, (∀ g ∈ bl s'.lv.lev (Sel true L), inner ℂ y g = 0) ∧
      ‖V (cp fun i => x - selProj s.lv.lev (sgn n) (φ i.2 L) x) - y‖ ≤ s.lam * ‖x‖
  test : Even n → ∃ μ : ℝ, 0 < μ ∧ 4 * s'.lam ≤ μ * s.lam ^ 2 ∧ ∀ (R : ℝ) (v w : s.lv.E) (x y : s'.lv.E),
    ‖x‖ ≤ 1 / s.lam → ‖y‖ ≤ 1 / s.lam → ‖x - V (cp fun _ => v)‖ ≤ R → ‖y - V (cp fun _ => w)‖ ≤ R →
    (∀ a, (∀ g ∈ bl s'.lv.lev (Sel false a), √2 * R + s.lam ≤ ‖V (cp fun _ => v) - g‖) ∨
      ∀ g, (∀ u ∈ bl s'.lv.lev (Sel true a), inner ℂ g u = 0) → √2 * R + s.lam ≤ ‖V (cp fun _ => w) - g‖) →
    ∃ G ∈ s'.lv.lev.WW 2, μ ≤ (inner ℂ y (G x)).re

attribute [instance] Sp.fA Sp.nA Sp.fκ

/-- A positive number below finitely many positive numbers. -/
theorem exists_pos_le₅ {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    ∃ x : ℝ, 0 < x ∧ x ≤ a ∧ x ≤ b ∧ x ≤ c ∧ x ≤ d ∧ x ≤ e := by
  refine ⟨min a (min b (min c (min d e))), lt_min ha (lt_min hb (lt_min hc (lt_min hd he))), min_le_left _ _, ?_, ?_,
    ?_, ?_⟩
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))

/-- **The choice of `λ_n`**, below a given bound. -/
theorem exists_state (n : ℕ) {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) (lv : Lv (Om (FL χ k N))) {b : ℝ} (hb : 0 < b) :
    ∃ (lam gap : ℝ) (h1 : 0 < lam) (h2 : 0 < gap) (h3 : ∀ (s : Bool) (a : FL χ k N) (p : Om (FL χ k N)), ¬ Sel s a p →
      ∀ x, lv.lev.pr p x = x → ‖selProj lv.lev s a x‖ ≤ (1 - gap) * ‖x‖) (h4 : 24 * lam ≤ gap),
      lam ≤ b ∧ Ok n (⟨k, N, hk, hN, lv, lam, gap, h1, h2, h3, h4⟩ : St χ) := by
  obtain ⟨g, hg, hg'⟩ := exists_gap lv.lev
  have hK : 0 ≤ ∑ p, ‖lv.lev.pr p‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hd : (0 : ℝ) < lv.d := by exact_mod_cast lv.lev.pos
  have h2n : (0 : ℝ) < (1 / 2) ^ (n + 6) := by positivity
  have hnd : (0 : ℝ) < ((n : ℝ) + 1) ^ lv.d := by positivity
  obtain ⟨x, hx, x1, x2, x3, x4, x5⟩ := exists_pos_le₅ hb h2n (show 0 < g / 24 by positivity)
    (show 0 < (1 / 2) ^ (n + 6) / (1 + ∑ p, ‖lv.lev.pr p‖) by positivity)
    (show 0 < (((n : ℝ) + 1) ^ lv.d)⁻¹ / (2 * lv.d) by positivity)
  refine ⟨x, g, hx, hg, hg', by linarith, x1, x2, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)] at x4
    change (1 + ∑ p, ‖lv.lev.pr p‖) * x ≤ _
    linarith
  · rw [le_div_iff₀ (by positivity)] at x5
    change 2 * (lv.d : ℝ) * x ≤ _
    linarith

/-- The start of the recursion: a level over every finite lattice. -/
theorem exists_start (P : Type) [Lattice P] [BoundedOrder P] [Fintype P] : Nonempty (Lv (Om P)) := by
  obtain ⟨D, _, _, _, z, u, hz, hzn⟩ := exists_module (d := 3) (by norm_num) (h := 1 / 8) (by norm_num) (by norm_num)
  let v : Om P → PiLp 2 fun _ : Om P => D := fun p => sg p (u ())
  have hbs : ∀ (l : ℕ) (p : Om P) (x : D), ((bd fun _ : Om P => z) ^ l) (sg p x) = sg p ((z ^ l) x) := by
    intro l
    induction l with
    | zero => exact fun _ _ => rfl
    | succ l ih =>
      intro p x
      rw [pow_succ_apply, ih, pow_succ_apply]
      refine piLp_ext fun q => ?_
      rw [bd_apply]
      by_cases hq : q = p
      · rw [hq, sg_self, sg_self]
      · rw [sg_ne hq, sg_ne hq, map_zero]
  suffices h : IsLevel (bd fun _ : Om P => z) v 3 from
    ⟨{ E := PiLp 2 fun _ : Om P => D, S := _, v := _, d := _, lev := h }⟩
  refine IsLevel.of_span (by norm_num) ?_ ?_ ?_ fun x _ => ?_
  · refine ContinuousLinearMap.ext fun x => ?_
    rw [← sum_sg x, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [hbs, hz.pow]
    exact (sgL p).map_zero
  · exact lt_of_le_of_lt (norm_bd_le (by norm_num) fun _ => hzn) (by norm_num)
  · rw [finrank_piLp, hz.finrank, Fintype.card_unit, one_mul]
  · rw [← sum_sg x]
    refine Submodule.sum_mem _ fun p _ => ?_
    have h2 := Submodule.mem_map_of_mem (f := sgL (F := D) p) (hz.span (Submodule.mem_top (x := x p)))
    rw [Submodule.map_span] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨⟨_, l⟩, rfl⟩, rfl⟩
    exact ⟨(p, l), hbs l p (u ())⟩

/-- **One step of the recursion.** -/
theorem exists_step (hX : IsCompactOrderedLattice X) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig)
    (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {ζ : ℕ → ℂ} (hζ : ∀ n, ζ n ∈ Sig) (n : ℕ) (s : St χ)
    (hs : Ok n s) : ∃ s' : St χ, Ok (n + 1) s' ∧ Nonempty (Sp Sig ζ n s s') := by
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
  obtain ⟨lv', V, κ, _, r, ν, a0, a1, a2, a3, a4, a5, ⟨C, hC, a6⟩, a7, a8⟩ := next s.lv φ (fun α => (h3 α).1)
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
  obtain ⟨b, hb, c1, c2, c3, -, -⟩ := exists_pos_le₅ (half_pos hl) (div_pos hl hC)
    (show 0 < μ * s.lam ^ 2 / 4 by positivity) one_pos one_pos
  obtain ⟨lam', gap', g1, g2, g3, g4, g5, hok⟩ := exists_state (n + 1) hk' hN' lv' hb
  refine ⟨⟨k', N', hk', hN', lv', lam', gap', g1, g2, g3, g4⟩, hok, ⟨{
    k_ge := h1, N_ge := h2, A := A, t := t, φ := φ, c := c, p1 := p1, p2 := p2, p3 := p3, p5 := p5, V := V,
    κ := κ ⊕ Fin m, r := r', ν := Sum.elim ν fun _ => 0, ortho := b1, range := b2, full := b3, mem := ?_,
    sub := fun hn => ?_, dim := a0, near := ?_, half := g5.trans c1, lift := ⟨C, hC, ?_, fun G hG => ?_⟩, proj := a7,
    test := fun hn => ⟨μ, hμ, ?_, hμ' hn⟩ }⟩⟩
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

variable (χ) in
/-- A sequence of states and steps. -/
structure Run (Sig : Set ℂ) (ζ : ℕ → ℂ) where
  /-- The states. -/
  st : ℕ → St χ
  ok : ∀ n, Ok n (st n)
  /-- The steps. -/
  sp : ∀ n, Sp Sig ζ n (st n) (st (n + 1))
  disc : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8

/-- **The recursion.** -/
theorem exists_run (hX : IsCompactOrderedLattice X) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig)
    (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {ζ : ℕ → ℂ} (hζ : ∀ n, ζ n ∈ Sig) :
    Nonempty (Run χ Sig ζ) := by
  obtain ⟨lv⟩ := exists_start (FL χ 1 1)
  obtain ⟨lam, gap, h1, h2, h3, h4, -, h5⟩ := exists_state (χ := χ) 0 le_rfl le_rfl lv one_pos
  choose f hf1 hf2 using fun (n : ℕ) (s : {s : St χ // Ok n s}) =>
    exists_step hX hJ hSc h0S hS8 hζ n s.1 s.2
  let st : ∀ n, {s : St χ // Ok n s} := fun n => Nat.rec ⟨_, h5⟩ (fun n s => ⟨f n s, hf1 n s⟩) n
  exact ⟨{ st := fun n => (st n).1, ok := fun n => (st n).2, sp := fun n => (hf2 n (st n)).some, disc := hS8 }⟩

/-! ### The limit -/

variable {Sig : Set ℂ} {ζ : ℕ → ℂ}

/-- The tower of a run. -/
noncomputable def Run.tw (R : Run χ Sig ζ) : Tw Sig where
  E n := (R.st n).lv.E
  S n := (R.st n).lv.S
  d n := (R.st n).lv.d
  d_pos n := (R.st n).lv.lev.pos
  pw n := (R.st n).lv.lev.pow
  nS n := (R.st n).lv.lev.norm.le
  K n := Bool × (R.sp n).A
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
  lam_zero_le := (R.ok 0).pow.trans (pow_le_one₀ (by norm_num) (by norm_num))
  half n := (R.sp n).half
  near n := (R.sp n).near
  small n := (R.ok n).small
  disc := R.disc

theorem Run.nonempty_om (R : Run χ Sig ζ) (n : ℕ) : Nonempty (Om (FL χ (R.st n).k (R.st n).N)) := by
  have _ := nontrivial_FL hχ.out (R.st n).hk (R.st n).hN
  exact ⟨⟨(⊤, ⊥), fun h => bot_ne_top (le_antisymm bot_le h)⟩⟩

theorem Run.exists_emt (R : Run χ Sig ζ) : Nonempty (Emt R.tw ell2) := by
  refine FinInv.CompLat.exists_emt R.tw ?_ fun n => ?_
  · have h1 : Module.finrank ℂ (R.tw.E 0) = Fintype.card (Om (FL χ (R.st 0).k (R.st 0).N)) * (R.st 0).lv.d :=
      (R.st 0).lv.lev.finrank
    have _ := R.nonempty_om 0
    rw [h1]
    exact Nat.mul_pos Fintype.card_pos (R.st 0).lv.lev.pos
  · change 2 ≤ Fintype.card (Bool × (R.sp n).A)
    rw [Fintype.card_prod, Fintype.card_bool]
    have : 0 < Fintype.card (R.sp n).A := Fintype.card_pos
    omega

section Limit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : Run χ Sig ζ}
  (e : Emt R.tw H)

/-- **Lemma 5.1** for the polynomials of the step `n`: families of operators in `𝒥(E_n)₁` on the copies are approximated
by polynomials in `T`. -/
theorem Run.cert' (n : ℕ) (G : Bool × (R.sp n).A → (R.st n).lv.E →L[ℂ] (R.st n).lv.E)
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

end Limit

/-- **The operator on `ℓ²`**: a run with its limit, and `σ(T) = Σ`. -/
theorem exists_limit (hX : IsCompactOrderedLattice X) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig)
    (hSk : IsClosed Sig) (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) :
    ∃ (ζ : ℕ → ℂ) (R : Run χ Sig ζ) (e : Emt R.tw ell2), spectrum ℂ e.T = Sig := by
  obtain ⟨ζ, hζ1, hζ2⟩ := exists_points hSc.nonempty
  obtain ⟨R⟩ := exists_run (χ := χ) hX hJ hSc h0S hS8 hζ1
  obtain ⟨e⟩ := R.exists_emt
  exact ⟨ζ, R, e, Run.spectrum_eq e hSk h0S hζ2⟩

end Recursion

end FinInv.CompLat
