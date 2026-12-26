import FinInv.SpaceHRun
import FinInv.SpaceFam

/-!
# The recursion for all triples of points

The recursion of `FinInv/SpaceHRun.lean` with `next4` (`FinInv/SpaceFam.lean`) in place of `next3`. The result is again
a `Run` with additional properties, so that all theorems on a `Run` apply to it.

* `tp V`: the family of sets of pairs of elements of the lattice `KX V` that consists of `{(1, 0)}` and of the sets
  `{(s_i, t_i) : i = 0, 1, 2}` with three different points `s_i` of `V` and three different points `t_i` of `V`. In
  `tri V` (`FinInv/SpaceHRun.lean`) one has `s_i = t_i`.
* `forcing_tp`: the hypothesis `Forcing` of the step for this family. Let `i ≠ 0` and `c ≠ 1`. At most one of the points
  `t_j` is `≥ i`, and at most one of the points `s_j` is `≤ c`. So one of the three indices is left.
* `Run.KS`: the properties. Part (c) of the step holds for families of vectors. For the number `ϖ` in part (g) of the
  step, `128 λ_{n+1} ≤ ϖ²`. And `λ_n (|V_{n+1}|⁶ + 1) ≤ 2^{-n}`. The sets `V_n` are given before the recursion, so
  this bound can be used in the choice of `λ_n`.
* `exists_step4`, `exists_run4`, `exists_limit4`: the recursion.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Space

open Polynomial FinInv.Base0 FinInv.Q81 FinInv.CompLat ISP ISP.Base41 Classical Filter Topology

universe u

/-- The family of sets of pairs. -/
def tp (V : Type) : Set (Set (KX V × KX V)) :=
  {T | T = {(ktop, kbot)} ∨ ∃ s t : Fin 3 → V, Function.Injective s ∧ Function.Injective t ∧
    T = Set.range fun i => (kin (s i), kin (t i))}

/-- **The hypothesis of part (g).** -/
theorem forcing_tp {V V' A : Type} (φ : A → KX V' →o KX V) (h0 : ∀ α, φ α ⊥ = ⊥) (h1 : ∀ α, φ α ⊤ = ⊤) :
    Forcing φ (fun _ => {i | i ≠ kbot}) (fun _ => {c | c ≠ ktop}) (tp V') where
  nonempty := ⟨_, Or.inl rfl⟩
  row i hi hb := by
    obtain ⟨α, h⟩ := hi
    exact h (by rw [hb]; exact h0 α)
  col c hc ht := by
    obtain ⟨α, h⟩ := hc
    exact h (by rw [ht]; exact h1 α)
  top := kbot_ne_ktop.symm
  bot := kbot_ne_ktop
  mono_row _ := Set.Subset.rfl
  mono_col _ := Set.Subset.rfl
  pair l _ T hT i hi c hc := by
    rcases hT with rfl | ⟨s, t, hs, ht, rfl⟩
    · exact ⟨_, rfl, fun h => hi (le_antisymm h (kbot_le i)), fun h => hc (le_antisymm (le_ktop c) h),
        kbot_ne_ktop.symm, kbot_ne_ktop⟩
    · -- an index `j` with `i ≠ t_j` and `c ≠ s_j`
      obtain ⟨j, h2, h3⟩ : ∃ j : Fin 3, i ≠ kin (t j) ∧ c ≠ kin (s j) := by
        by_contra hcon
        push Not at hcon
        have hinj : ∀ {x y : V'}, (kin x : KX V') = kin y → x = y := fun h => Sum.inl.inj h
        have e1 : ∀ j j' : Fin 3, i = kin (t j) → i = kin (t j') → j = j' := fun j j' h h' =>
          ht (hinj (h.symm.trans h'))
        have e2 : ∀ j j' : Fin 3, c = kin (s j) → c = kin (s j') → j = j' := fun j j' h h' =>
          hs (hinj (h.symm.trans h'))
        by_cases k0 : i = kin (t 0)
        · exact absurd (e2 1 2 (hcon 1 fun h => absurd (e1 0 1 k0 h) (by decide))
            (hcon 2 fun h => absurd (e1 0 2 k0 h) (by decide))) (by decide)
        · by_cases k1 : i = kin (t 1)
          · exact absurd (e2 0 2 (hcon 0 k0) (hcon 2 fun h => absurd (e1 1 2 k1 h) (by decide))) (by decide)
          · exact absurd (e2 0 1 (hcon 0 k0) (hcon 1 k1)) (by decide)
      exact ⟨_, ⟨j, rfl⟩, fun h => h2 (le_kin hi h), fun h => h3 (kin_le hc h), kin_ne_kbot _, kin_ne_ktop _⟩

variable {Y : Sys}

/-- **One step of the recursion**, with the additional properties. -/
theorem exists_step4 {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig) (h0S : (0 : ℂ) ∈ Sig)
    (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {ζ : ℕ → ℂ} (hζ : ∀ n, ζ n ∈ Sig) (n : ℕ) (s : St Y Sig n) :
    ∃ (s' : St Y Sig (n + 1)) (sp : Sp Sig ζ n s s'),
      PF s.lv (Y.φ n) (sgn n) s.lam s'.lv sp.V ∧
        (∃ ϖ : ℝ, 0 < ϖ ∧ PG s.lv s.lam s'.lv sp.V (tp (Y.V (n + 1))) ϖ ∧ 128 * s'.lam ≤ ϖ ^ 2) ∧
        s'.lam * ((Fintype.card (Y.V (n + 1 + 1)) : ℝ) ^ 6 + 1) ≤ (1 / 2) ^ (n + 1) := by
  have hl := s.lam_pos
  have hl1 : s.lam < 1 := lt_of_le_of_lt s.pow (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  obtain ⟨lv', V, κ, _, r, ν, ⟨a0, a1, a2, a3, a4, a5, ⟨C, hC, a6⟩, a7, a8, a9⟩, af, ϖ, hϖ, a10⟩ :=
    next4 s.lv (Y.φ n) (Y.φ_bot n)
    (Y.φ_top n) (sgn n) hl (half_pos hl) hl hl1 hJ hSc h0S hS8 (if Even n then ∅ else {ζ n}) (by
      intro ξ hξ
      split_ifs at hξ
      · exact absurd hξ (Finset.notMem_empty ξ)
      · rw [Finset.mem_singleton.1 hξ]
        exact hζ n) (forcing_tp (Y.φ n) (Y.φ_bot n) (Y.φ_top n))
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
  obtain ⟨b, hb, c1, c2, c3, c4, c5⟩ := exists_pos_le₅ (half_pos hl) (div_pos hl hC)
    (show 0 < μ * s.lam ^ 2 / 4 by positivity) (show 0 < ϖ ^ 2 / 128 by positivity)
    (show 0 < (1 / 2 : ℝ) ^ (n + 1) / ((Fintype.card (Y.V (n + 1 + 1)) : ℝ) ^ 6 + 1) by positivity)
  obtain ⟨s', rfl, g5⟩ := exists_state hJ (n + 1) lv' hb
  refine ⟨s', {
    V := V, κ := κ ⊕ Fin m, r := r', ν := Sum.elim ν fun _ => 0, ortho := b1, range := b2, full := b3, mem := ?_,
    sub := fun hn => ?_, dim := a0, near := ?_, half := g5.trans c1, lift := ⟨C, hC, ?_, fun G hG => ?_⟩, proj := a7,
    test := fun hn => ⟨μ, hμ, ?_, hμ' hn⟩, pe := a9 }, af, ⟨ϖ, hϖ, a10, ?_⟩, ?_⟩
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
  · linarith [g5.trans c4]
  · exact (le_div_iff₀ (by positivity)).1 (g5.trans c5)

/-- The additional properties of a run. -/
structure Run.KS {Sig : Set ℂ} {ζ : ℕ → ℂ} (R : Run Y Sig ζ) : Prop where
  fam : ∀ n, PF (R.st n).lv (Y.φ n) (sgn n) (R.st n).lam (R.st (n + 1)).lv (R.sp n).V
  pg : ∀ n, ∃ ϖ : ℝ, 0 < ϖ ∧ PG (R.st n).lv (R.st n).lam (R.st (n + 1)).lv (R.sp n).V (tp (Y.V (n + 1))) ϖ ∧
    128 * (R.st (n + 1)).lam ≤ ϖ ^ 2
  small : ∀ n, (R.st n).lam * ((Fintype.card (Y.V (n + 1)) : ℝ) ^ 6 + 1) ≤ (1 / 2) ^ n

/-- **The recursion.** -/
theorem exists_run4 {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig) (h0S : (0 : ℂ) ∈ Sig)
    (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {ζ : ℕ → ℂ} (hζ : ∀ n, ζ n ∈ Sig) : ∃ R : Run Y Sig ζ, R.KS := by
  obtain ⟨lv⟩ := exists_start (Y.lat 0)
  obtain ⟨s₀, -, h0⟩ := exists_state (Y := Y) hJ 0 lv
    (show 0 < (1 : ℝ) / ((Fintype.card (Y.V (0 + 1)) : ℝ) ^ 6 + 1) by positivity)
  choose f g hf using fun (n : ℕ) (s : St Y Sig n) => exists_step4 hJ hSc h0S hS8 hζ n s
  let st : ∀ n, St Y Sig n := fun n => Nat.rec s₀ (fun n s => f n s) n
  refine ⟨{ st := st, sp := fun n => g n (st n), disc := hS8 }, fun n => (hf n (st n)).1, fun n => (hf n (st n)).2.1,
    fun n => ?_⟩
  cases n with
  | zero =>
    rw [pow_zero]
    exact (le_div_iff₀ (by positivity)).1 h0
  | succ n => exact (hf n (st n)).2.2

/-- **The operator on `ℓ²`.** -/
theorem exists_limit4 (Y : Sys) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig) (hSk : IsClosed Sig)
    (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) :
    ∃ (ζ : ℕ → ℂ) (R : Run Y Sig ζ) (e : Emt R.tw ell2), R.KS ∧ spectrum ℂ e.T = Sig := by
  obtain ⟨ζ, hζ1, hζ2⟩ := FinInv.Base0.exists_points hSc.nonempty
  obtain ⟨R, hR⟩ := exists_run4 (Y := Y) hJ hSc h0S hS8 hζ1
  obtain ⟨e⟩ := R.exists_emt
  exact ⟨ζ, R, e, hR, Run.spectrum_eq e hSk h0S hζ2⟩

end FinInv.Space
