import FinInv.TreeLSys
import FinInv.GenLStep
import FinInv.GenRun

/-!
# One choice of the construction for all sets of nodes and a finite lattice

The notation is that of `FinInv/TreeLSys.lean` and `FinInv/GenLStep.lean`. As in `FinInv/TreeRun.lean`, the states are
chosen for all sets `S` of nodes at the same time, such that the state at the time `n` depends only on the nodes in
`S` that are born up to this time.

* `next L S n q`: a chosen state for the set `trunc n S` of all nodes in `S` that are born up to the time `n + 1`.
  `next_step`: it is obtained from `q` by a step with the maps `phiO L S n`.
* `sts L S`: the sequence of the states, defined by recursion. `sts_congr`: if `S` and `S'` contain the same nodes
  that are born up to the time `n`, then `sts L S n = sts L S' n`.
* `spT L S n`: the data of the step. `gl L S`: the run as a recursion in the sense of `FinInv/GenRun.lean`. `gl_emb`:
  the data for the embedding. `le_d`: the blocks of `E_n` have a dimension `≥ n`.
-/

namespace FinInv.TreeL

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Space FinInv.Gen FinInv.Tree Classical

variable (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L]

/-- The states at the time `n`. -/
abbrev Q (n : ℕ) : Type _ := LQ (Un L (Vt n)) n

/-- The steps for the set `S`. -/
def Step (S : ℕ → Bool) (n : ℕ) (q : Q L n) (q' : Q L (n + 1)) : Prop :=
  LStep (phiO L S n) (tri L (Vt (n + 1))) n q q'

theorem exists_tstep (S : ℕ → Bool) (n : ℕ) (q : Q L n) : ∃ q' : Q L (n + 1), Step L S n q q' :=
  exists_lqstep (phiO L S n) (phiO_bot L S n) (phiO_top L S n)
    (forcing_tri (phiO L S n) (phiO_bot L S n) (phiO_top L S n)) n q

/-- The nodes in `S` that are born up to the time `n + 1`. -/
def trunc (n : ℕ) (S : ℕ → Bool) : ℕ → Bool := fun i => if bt i ≤ n + 1 then S i else false

theorem trunc_eq (n : ℕ) (S : ℕ → Bool) : ∀ i, bt i ≤ n + 1 → trunc n S i = S i := fun _ hi => ite_eq_left hi

theorem trunc_congr {n : ℕ} {S S' : ℕ → Bool} (h : ∀ i, bt i ≤ n + 1 → S i = S' i) : trunc n S = trunc n S' := by
  funext i
  unfold trunc
  split_ifs with hi
  exacts [h i hi, rfl]

/-- A chosen state. -/
noncomputable def next₀ (S : ℕ → Bool) (n : ℕ) (q : Q L n) : Q L (n + 1) := (exists_tstep L S n q).choose

/-- The chosen state, which depends only on the nodes in `S` that are born up to the time `n + 1`. -/
noncomputable def next (S : ℕ → Bool) (n : ℕ) (q : Q L n) : Q L (n + 1) := next₀ L (trunc n S) n q

theorem next_step (S : ℕ → Bool) (n : ℕ) (q : Q L n) : Step L S n q (next L S n q) := by
  have h1 : Step L (trunc n S) n q (next L S n q) := (exists_tstep L (trunc n S) n q).choose_spec
  unfold Step at h1 ⊢
  rwa [phiO_congr L (trunc_eq n S)] at h1

theorem next_congr {n : ℕ} {S S' : ℕ → Bool} (h : ∀ i, bt i ≤ n + 1 → S i = S' i) (q : Q L n) :
    next L S n q = next L S' n q := congrArg (fun S => next₀ L S n q) (trunc_congr h)

/-- **The states** for the set `S`. -/
noncomputable def sts (S : ℕ → Bool) : ∀ n, Q L n :=
  fun n => Nat.rec (exists_lqfirst (Un L (Vt 0))).some (fun n q => next L S n q) n

theorem sts_succ (S : ℕ → Bool) (n : ℕ) : sts L S (n + 1) = next L S n (sts L S n) := rfl

/-- **Coherence.** -/
theorem sts_congr {S S' : ℕ → Bool} : ∀ {n : ℕ}, (∀ i, bt i ≤ n → S i = S' i) → sts L S n = sts L S' n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sts_succ, sts_succ, sts_congr fun i hi => h i (hi.trans (Nat.le_succ n)), next_congr L h]

theorem sts_step (S : ℕ → Bool) (n : ℕ) : Step L S n (sts L S n) (sts L S (n + 1)) := next_step L S n (sts L S n)

/-- The data of the steps. -/
noncomputable def spT (S : ℕ → Bool) (n : ℕ) :
    LSp (phiO L S n) (tri L (Vt (n + 1))) n (sts L S n).st (sts L S (n + 1)).st := (sts_step L S n).choose

/-- **The run** for the set `S`. -/
noncomputable def gl (S : ℕ → Bool) : GT {0} where
  P n := Un L (Vt n)
  A n := Nd (n + 1) → Bool
  φ := phiO L S
  lv n := (sts L S n).st.lv
  lam n := (sts L S n).st.lam
  V n := (spT L S n).V
  κ n := (spT L S n).κ
  r n := (spT L S n).r
  ν n := (spT L S n).ν
  lam_pos n := (sts L S n).st.lam_pos
  pow n := (sts L S n).st.pow
  kap n := (sts L S n).st.kap
  small n := (sts L S n).st.small
  half n := (spT L S n).half
  ortho n := (spT L S n).ortho
  range n := (spT L S n).range
  full n := (spT L S n).full
  mem n := (spT L S n).mem
  near n := (spT L S n).near
  disc := norm_nil_le
  lift n := (spT L S n).lift
  test n := (spT L S n).test
  fam n := (spT L S n).fam

theorem gl_emb (S : ℕ → Bool) (n : ℕ) :
    EStep ((gl L S).tw.V n) ((gl L S).tw.r n) (sts L S n).d (sts L S (n + 1)).d := (sts_step L S n).choose_spec

/-- **The dimension of the blocks.** -/
theorem le_d (S : ℕ → Bool) (n : ℕ) : n ≤ ((gl L S).lv n).d := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact lt_of_le_of_lt ih (spT L S n).dim

end FinInv.TreeL
