import FinInv.TreeSys
import FinInv.TreeTower
import FinInv.SpaceFRun

/-!
# One choice of the construction for all sets of nodes

The notation is that of `FinInv/TreeSys.lean`. The step of the construction is given by the existence statement
`exists_step4` (`FinInv/SpaceFRun.lean`). Here the states are chosen for all sets `S` of nodes at the same time, such
that the state at the time `n` depends only on the numbers `≤ n` in `S`.

* `Q n`: the states at the time `n`: a level over the lattice `Vt n ∪ {0, 1}`, a number `λ`, and data for the
  embedding into `ℓ²` (`EmbD`, `FinInv/TreeEmb.lean`). This type does not depend on `S`.
* `Step S n q q'`: the state `q'` is obtained from `q` by a step with the maps `phi S n`. The step also satisfies part
  (c) for families (`PF`), and the data for the embedding are related by `EStep`.
* `exists_tstep`: a step exists. `Step.congr`: the relation depends only on the numbers `≤ n + 1` in `S`.
* `next S n q`: a chosen state for the set `trunc n S = {i ∈ S : i ≤ n + 1}`. `sts S`: the sequence of the states,
  defined by recursion. `sts_congr`: if `S` and `S'` contain the same numbers `≤ n`, then `sts S n = sts S' n`.
* `trun S`: the run for `S`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Tree

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Space Classical Polynomial

/-- The states. -/
structure Q (n : ℕ) where
  /-- The level and the number `λ`. The empty set is used only to fix the type. -/
  st : St (sys fun _ => false) {0} n
  /-- The data for the embedding. -/
  d : EmbD st.lv.E

/-- The state of the recursion for `S`. -/
def cv (S : ℕ → Bool) {n : ℕ} (s : St (sys fun _ => false) {0} n) : St (sys S) {0} n :=
  ⟨s.lv, s.lam, s.lam_pos, s.pow, s.kap, s.small, s.okC⟩

/-- A step with all its properties. -/
def Step (S : ℕ → Bool) (n : ℕ) (q : Q n) (q' : Q (n + 1)) : Prop :=
  ∃ sp : Sp {0} (fun _ => 0) n (cv S q.st) (cv S q'.st),
    PF q.st.lv (phiO S n) (sgn n) q.st.lam q'.st.lv sp.V ∧ EStep sp.V sp.r q.d q'.d

theorem smallPoly_zero : SmallPoly {0} 0 := fun m ε hε p hp => ⟨p, by rw [sub_self]; exact dvd_zero _, fun z hz => by
  rw [show z = 0 from hz, hp, norm_zero]
  exact hε.le⟩

theorem norm_zero_le : ∀ z ∈ ({0} : Set ℂ), ‖z‖ ≤ 1 / 8 := fun z hz => by
  rw [show z = 0 from hz, norm_zero]
  norm_num

/-- **A step exists.** -/
theorem exists_tstep (S : ℕ → Bool) (n : ℕ) (q : Q n) : ∃ q' : Q (n + 1), Step S n q q' := by
  obtain ⟨s', sp, h1, -, -⟩ := exists_step4 (Y := sys S) (Sig := {0}) smallPoly_zero isConnected_singleton rfl
    norm_zero_le (ζ := fun _ => 0) (fun _ => rfl) n (cv S q.st)
  obtain ⟨d', hd'⟩ := exists_emb_step sp.ortho sp.range sp.full q.d
  exact ⟨⟨⟨s'.lv, s'.lam, s'.lam_pos, s'.pow, s'.kap, s'.small, s'.okC⟩, d'⟩, sp, h1, hd'⟩

/-- The step depends only on an initial part of `S`. -/
theorem Step.congr {S S' : ℕ → Bool} {n : ℕ} (h : ∀ i ≤ n + 1, S i = S' i) {q : Q n} {q' : Q (n + 1)}
    (hs : Step S n q q') : Step S' n q q' := by
  obtain ⟨sp, h1, h2⟩ := hs
  have h3 : phiO S n = phiO S' n := phiO_congr h
  refine ⟨⟨sp.V, sp.κ, sp.r, sp.ν, sp.ortho, sp.range, sp.full, sp.mem, sp.sub, sp.dim, sp.near, sp.half, sp.lift, ?_,
    sp.test, sp.pe⟩, ?_, h2⟩
  · have h4 := sp.proj
    change ∀ (x : q.st.lv.E) (L : KX (Vt (n + 1))), (∃ y ∈ bl (cv S q'.st).lv.lev (Sel false L),
        ‖sp.V (cp fun i => selProj q.st.lv.lev (sgn n) (phiO S n i.2 L) x) - y‖ ≤ q.st.lam * ‖x‖) ∧
      ∃ y, (∀ g ∈ bl (cv S q'.st).lv.lev (Sel true L), inner ℂ y g = 0) ∧
        ‖sp.V (cp fun i => x - selProj q.st.lv.lev (sgn n) (phiO S n i.2 L) x) - y‖ ≤ q.st.lam * ‖x‖ at h4
    rw [h3] at h4
    exact h4
  · rw [h3] at h1
    exact h1

/-- The numbers `≤ n + 1` in `S`. -/
def trunc (n : ℕ) (S : ℕ → Bool) : ℕ → Bool := fun i => if i ≤ n + 1 then S i else false

theorem trunc_eq (n : ℕ) (S : ℕ → Bool) : ∀ i ≤ n + 1, trunc n S i = S i := fun _ hi => ite_eq_left hi

theorem trunc_congr {n : ℕ} {S S' : ℕ → Bool} (h : ∀ i ≤ n + 1, S i = S' i) : trunc n S = trunc n S' := by
  funext i
  unfold trunc
  split_ifs with hi
  exacts [h i hi, rfl]

/-- A chosen state. -/
noncomputable def next₀ (S : ℕ → Bool) (n : ℕ) (q : Q n) : Q (n + 1) := (exists_tstep S n q).choose

/-- The chosen state, which depends only on the numbers `≤ n + 1` in `S`. -/
noncomputable def next (S : ℕ → Bool) (n : ℕ) (q : Q n) : Q (n + 1) := next₀ (trunc n S) n q

theorem next_step (S : ℕ → Bool) (n : ℕ) (q : Q n) : Step S n q (next S n q) :=
  (exists_tstep (trunc n S) n q).choose_spec.congr (trunc_eq n S)

theorem next_congr {n : ℕ} {S S' : ℕ → Bool} (h : ∀ i ≤ n + 1, S i = S' i) (q : Q n) : next S n q = next S' n q :=
  congrArg (fun S => next₀ S n q) (trunc_congr h)

/-- A first state exists. -/
theorem exists_first : Nonempty (Q 0) := by
  obtain ⟨lv⟩ := exists_start ((sys fun _ => false).lat 0)
  obtain ⟨s, -, -⟩ := exists_state (Y := sys fun _ => false) smallPoly_zero 0 lv one_pos
  have hpos : 0 < Module.finrank ℂ s.lv.E := by
    have h1 : Module.finrank ℂ s.lv.E = Fintype.card (Om ((sys fun _ => false).lat 0)) * s.lv.d := s.lv.lev.finrank
    have _ := nonempty_om (sys fun _ => false) 0
    rw [h1]
    exact Nat.mul_pos Fintype.card_pos s.lv.lev.pos
  obtain ⟨d, -⟩ := exists_emb_start hpos
  exact ⟨⟨s, d⟩⟩

/-- **The states** for the set `S`. -/
noncomputable def sts (S : ℕ → Bool) : ∀ n, Q n :=
  fun n => Nat.rec exists_first.some (fun n q => next S n q) n

theorem sts_succ (S : ℕ → Bool) (n : ℕ) : sts S (n + 1) = next S n (sts S n) := rfl

/-- **Coherence.** The state at the time `n` depends only on the numbers `≤ n` in `S`. -/
theorem sts_congr {S S' : ℕ → Bool} : ∀ {n : ℕ}, (∀ i ≤ n, S i = S' i) → sts S n = sts S' n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sts_succ, sts_succ, sts_congr fun i hi => h i (hi.trans (Nat.le_succ n)), next_congr h]

theorem sts_step (S : ℕ → Bool) (n : ℕ) : Step S n (sts S n) (sts S (n + 1)) := next_step S n (sts S n)

/-- **The run** for the set `S`. -/
noncomputable def trun (S : ℕ → Bool) : Run (sys S) {0} (fun _ => 0) where
  st n := cv S (sts S n).st
  sp n := (sts_step S n).choose
  disc := norm_zero_le

theorem trun_fam (S : ℕ → Bool) (n : ℕ) : PF (sts S n).st.lv (phiO S n) (sgn n) (sts S n).st.lam (sts S (n + 1)).st.lv
    ((trun S).sp n).V := (sts_step S n).choose_spec.1

theorem trun_emb (S : ℕ → Bool) (n : ℕ) : EStep ((trun S).sp n).V ((trun S).sp n).r (sts S n).d (sts S (n + 1)).d :=
  (sts_step S n).choose_spec.2

end FinInv.Tree
