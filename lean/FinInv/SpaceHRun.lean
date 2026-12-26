import FinInv.SpaceRun
import FinInv.CompLatHRun

/-!
# The recursion with the condition for reflexivity

The recursion of `FinInv/SpaceRun.lean` with `next3` (`FinInv/CompLatForceD.lean`) in place of `next2`, as in
`FinInv/CompLatHRun.lean`. The result is a `Run` with an additional property, so that all theorems on a `Run` apply to
it.

* `tri V`: the family of sets of pairs of elements of the lattice `KX V` that consists of `{(1, 0)}` and of the sets
  `{(s, s), (t, t), (u, u)}` for all different points `s, t, u` of `V`.
* `forcing_tri`: the hypothesis `Forcing` of `stmt_next3` for this family. Let `i ≠ 0` and `c ≠ 1`. Among three
  different points at most one is `≥ i`, and at most one is `≤ c`.
* `Run.Hull`, `exists_step3`, `exists_run3`, `exists_limit3`: the recursion. The number `λ_{n+1}` is at most `ϖ/16`
  for the number `ϖ` in part (g) of the step.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Space

open Polynomial FinInv.Base0 FinInv.Q81 FinInv.CompLat ISP ISP.Base41 Classical Filter Topology

universe u

/-- The family of sets of pairs. -/
def tri (V : Type) : Set (Set (KX V × KX V)) :=
  {T | T = {(ktop, kbot)} ∨ ∃ s t u : V, s ≠ t ∧ s ≠ u ∧ t ≠ u ∧
    T = {(kin s, kin s), (kin t, kin t), (kin u, kin u)}}

theorem le_kin {V : Type} {i : KX V} {s : V} (hi : i ≠ kbot) (h : i ≤ kin s) : i = kin s := by
  rcases h with h | h | h
  · exact h
  · exact absurd h hi
  · exact absurd h (kin_ne_ktop s)

theorem kin_le {V : Type} {c : KX V} {s : V} (hc : c ≠ ktop) (h : kin s ≤ c) : c = kin s := by
  rcases h with h | h | h
  · exact h.symm
  · exact absurd h (kin_ne_kbot s)
  · exact absurd h hc

/-- **The hypothesis of part (g).** -/
theorem forcing_tri {V V' A : Type} (φ : A → KX V' →o KX V) (h0 : ∀ α, φ α ⊥ = ⊥) (h1 : ∀ α, φ α ⊤ = ⊤) :
    Forcing φ (fun _ => {i | i ≠ kbot}) (fun _ => {c | c ≠ ktop}) (tri V') where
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
    rcases hT with rfl | ⟨s, t, u, hst, hsu, htu, rfl⟩
    · refine ⟨_, rfl, fun h => hi (le_antisymm h (kbot_le i)), fun h => hc (le_antisymm (le_ktop c) h),
        kbot_ne_ktop.symm,
        kbot_ne_ktop⟩
    · -- a point that is neither `i` nor `c`
      obtain ⟨r, hr, h2, h3⟩ : ∃ r : V', (r = s ∨ r = t ∨ r = u) ∧ i ≠ kin r ∧ c ≠ kin r := by
        by_contra hcon
        push Not at hcon
        have hinj : ∀ {x y : V'}, (kin x : KX V') = kin y → x = y := fun h => Sum.inl.inj h
        by_cases hs : i = kin s
        · have ht := hcon t (Or.inr (Or.inl rfl)) fun h => hst (hinj (hs.symm.trans h))
          have hu := hcon u (Or.inr (Or.inr rfl)) fun h => hsu (hinj (hs.symm.trans h))
          exact htu (hinj (ht.symm.trans hu))
        · have hs' := hcon s (Or.inl rfl) hs
          by_cases ht : i = kin t
          · have hu := hcon u (Or.inr (Or.inr rfl)) fun h => htu (hinj (ht.symm.trans h))
            exact hsu (hinj (hs'.symm.trans hu))
          · exact hst (hinj (hs'.symm.trans (hcon t (Or.inr (Or.inl rfl)) ht)))
      refine ⟨(kin r, kin r), ?_, fun h => h2 (le_kin hi h), fun h => h3 (kin_le hc h), kin_ne_kbot r, kin_ne_ktop r⟩
      rcases hr with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

variable {Y : Sys}

/-- **One step of the recursion**, with the additional condition. -/
theorem exists_step3 {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig) (h0S : (0 : ℂ) ∈ Sig)
    (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {ζ : ℕ → ℂ} (hζ : ∀ n, ζ n ∈ Sig) (n : ℕ) (s : St Y Sig n) :
    ∃ (s' : St Y Sig (n + 1)) (sp : Sp Sig ζ n s s'),
      PG s.lv s.lam s'.lv sp.V (tri (Y.V (n + 1))) (16 * s'.lam) := by
  have hl := s.lam_pos
  have hl1 : s.lam < 1 := lt_of_le_of_lt s.pow (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  obtain ⟨lv', V, κ, _, r, ν, a0, a1, a2, a3, a4, a5, ⟨C, hC, a6⟩, a7, a8, a9, ϖ, hϖ, a10⟩ :=
    next3 s.lv (Y.φ n) (Y.φ_bot n)
    (Y.φ_top n) (sgn n) hl (half_pos hl) hl hl1 hJ hSc h0S hS8 (if Even n then ∅ else {ζ n}) (by
      intro ξ hξ
      split_ifs at hξ
      · exact absurd hξ (Finset.notMem_empty ξ)
      · rw [Finset.mem_singleton.1 hξ]
        exact hζ n) (forcing_tri (Y.φ n) (Y.φ_bot n) (Y.φ_top n))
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
    (show 0 < μ * s.lam ^ 2 / 4 by positivity) (show 0 < ϖ / 16 by positivity) one_pos
  obtain ⟨s', rfl, g5⟩ := exists_state hJ (n + 1) lv' hb
  refine ⟨s', {
    V := V, κ := κ ⊕ Fin m, r := r', ν := Sum.elim ν fun _ => 0, ortho := b1, range := b2, full := b3, mem := ?_,
    sub := fun hn => ?_, dim := a0, near := ?_, half := g5.trans c1, lift := ⟨C, hC, ?_, fun G hG => ?_⟩, proj := a7,
    test := fun hn => ⟨μ, hμ, ?_, hμ' hn⟩, pe := a9 }, pg_mono (ϖ := ϖ) a10 (by linarith [g5.trans c4])⟩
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

/-- The additional property of a run. -/
def Run.Hull {Sig : Set ℂ} {ζ : ℕ → ℂ} (R : Run Y Sig ζ) : Prop :=
  ∀ n, PG (R.st n).lv (R.st n).lam (R.st (n + 1)).lv (R.sp n).V (tri (Y.V (n + 1))) (16 * (R.st (n + 1)).lam)

/-- **The recursion.** -/
theorem exists_run3 {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig) (h0S : (0 : ℂ) ∈ Sig)
    (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {ζ : ℕ → ℂ} (hζ : ∀ n, ζ n ∈ Sig) : ∃ R : Run Y Sig ζ, R.Hull := by
  obtain ⟨lv⟩ := exists_start (Y.lat 0)
  obtain ⟨s₀, -, -⟩ := exists_state (Y := Y) hJ 0 lv one_pos
  choose f g hf using fun (n : ℕ) (s : St Y Sig n) => exists_step3 hJ hSc h0S hS8 hζ n s
  let st : ∀ n, St Y Sig n := fun n => Nat.rec s₀ (fun n s => f n s) n
  exact ⟨{ st := st, sp := fun n => g n (st n), disc := hS8 }, fun n => hf n (st n)⟩

/-- **The operator on `ℓ²`.** -/
theorem exists_limit3 (Y : Sys) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig) (hSk : IsClosed Sig)
    (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) :
    ∃ (ζ : ℕ → ℂ) (R : Run Y Sig ζ) (e : Emt R.tw ell2), R.Hull ∧ spectrum ℂ e.T = Sig := by
  obtain ⟨ζ, hζ1, hζ2⟩ := FinInv.Base0.exists_points hSc.nonempty
  obtain ⟨R, hR⟩ := exists_run3 (Y := Y) hJ hSc h0S hS8 hζ1
  obtain ⟨e⟩ := R.exists_emt
  exact ⟨ζ, R, e, hR, Run.spectrum_eq e hSk h0S hζ2⟩

end FinInv.Space
