import FinInv.TreeLUn
import FinInv.TreeSys

/-!
# Birth times, labels and maps

This belongs to T. S. Tomar, "Operators with invariant subspaces do not form a Borel set", Section 2. The nodes are
the natural numbers, as in `FinInv/SpecTree.lean`, and `par t` is the predecessor of the node `t`
(`FinInv/TreeSys.lean`).

* `bt t`: the birth time of the node `t`. If the first entry of the sequence `t` is `0`, `1` or `2`, then `bt t` is
  the number of the sequence with this entry replaced by `0`, and otherwise `bt t = t`. So the nodes `(0)⌢s`, `(1)⌢s`
  and `(2)⌢s` are born at the same time (`bt_twin`), as in the paper. This is used only for part (c) of the theorem.
* `bt_par_lt`: every node is born after its predecessor. `finite_bt`: at every time there are only finitely many nodes.
* `Vt n`: the labels at the time `n`, two for every node that is born up to this time.
* `phi L S n α`: the map of the lattice `Un L (Vt (n + 1))` into `Un L (Vt n)` for a function `α` with values in
  `{false, true}` on the set of the nodes. It is the identity on `L`. The labels of a node that is not good
  (`Good S t`: the node and all its predecessors belong to `S`) are mapped to `⊥`. Let `t` be good, and let
  `s = nd n t` be `t` or, if `t` is born at the time `n + 1`, its predecessor. If `s` is born at the time `n`, then
  both labels of `t` are mapped to `(s, false)`. Otherwise `(t, b)` is mapped to `(s, b)` or `(s, !b)`, according to
  the value `α t`.
* `phiO_congr`: the map depends only on the nodes in `S` that are born up to the time `n + 1`.
-/

namespace FinInv.TreeL

open FinInv.CompLat FinInv.Tree Classical

/-! ### Birth times -/

/-- The last entry of the sequence `t ≠ 0`. -/
def idx (t : ℕ) : ℕ := (Nat.unpair (t - 1)).2

theorem pair_par {t : ℕ} (ht : t ≠ 0) : Nat.pair (par t) (idx t) + 1 = t := by
  unfold par idx
  rw [Nat.pair_unpair]
  omega

theorem idx_pair (p i : ℕ) : idx (Nat.pair p i + 1) = i := by
  unfold idx
  rw [Nat.add_sub_cancel, Nat.unpair_pair]

/-- **The birth time** of a node. -/
def bt (t : ℕ) : ℕ :=
  if h : t = 0 then 0 else if par t = 0 then (if idx t ≤ 2 then 1 else t) else Nat.pair (bt (par t)) (idx t) + 1
termination_by t
decreasing_by exact par_lt (by omega)

theorem bt_zero : bt 0 = 0 := by
  rw [bt]
  exact dite_eq_left rfl

theorem bt_first {t : ℕ} (ht : t ≠ 0) (h : par t = 0) : bt t = if idx t ≤ 2 then 1 else t := by
  rw [bt, dite_eq_right ht, ite_eq_left h]

theorem bt_later {t : ℕ} (ht : t ≠ 0) (h : par t ≠ 0) : bt t = Nat.pair (bt (par t)) (idx t) + 1 := by
  rw [bt, dite_eq_right ht, ite_eq_right h]

theorem bt_pos {t : ℕ} (ht : t ≠ 0) : 0 < bt t := by
  by_cases h : par t = 0
  · rw [bt_first ht h]
    split_ifs <;> omega
  · rw [bt_later ht h]
    exact Nat.succ_pos _

/-- **The predecessor is born before.** -/
theorem bt_par_lt {t : ℕ} (ht : t ≠ 0) : bt (par t) < bt t := by
  by_cases h : par t = 0
  · rw [h, bt_zero]
    exact bt_pos ht
  · rw [bt_later ht h]
    exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)

theorem par_zero : par 0 = 0 := Nat.le_zero.1 (par_le 0)

theorem bt_par_le (t : ℕ) : bt (par t) ≤ bt t := by
  by_cases ht : t = 0
  · rw [ht, par_zero]
  · exact (bt_par_lt ht).le

theorem idx_le {t : ℕ} (ht : t ≠ 0) : idx t ≤ max (bt t) 2 := by
  by_cases h : par t = 0
  · rw [bt_first ht h]
    split_ifs with h1
    · exact h1.trans (le_max_right _ _)
    · refine le_trans ?_ (le_max_left _ _)
      exact (Nat.unpair_right_le _).trans (Nat.sub_le _ _)
  · rw [bt_later ht h]
    exact ((Nat.right_le_pair _ _).trans (Nat.le_succ _)).trans (le_max_left _ _)

/-- **Finitely many nodes** are born up to the time `n`. -/
theorem finite_bt (n : ℕ) : {t : ℕ | bt t ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton 0).subset fun t ht => ?_
    by_contra h
    exact absurd (bt_pos h) (not_lt.2 ht)
  | succ n ih =>
    have h1 := ((ih.prod (Set.finite_Iic (max (n + 1) 2))).image fun p : ℕ × ℕ => Nat.pair p.1 p.2 + 1).union
      (Set.finite_singleton 0)
    refine h1.subset fun t ht => ?_
    by_cases h : t = 0
    · exact Or.inr h
    · refine Or.inl ⟨(par t, idx t), ⟨?_, ?_⟩, pair_par h⟩
      · exact Nat.le_of_lt_succ ((bt_par_lt h).trans_le ht)
      · exact (idx_le h).trans (max_le_max_right 2 ht)

/-- **Nodes that are born together.** -/
theorem bt_twin {i : ℕ} (hi : i ≤ 2) (s : ℕ → ℕ) (k : ℕ) : bt (nod (cons i s) (k + 1)) = nod (cons 0 s) (k + 1) := by
  have h0 : ∀ (x : ℕ → ℕ) (k : ℕ), nod x (k + 1) ≠ 0 := fun x k => Nat.succ_ne_zero _
  have h1 : ∀ (x : ℕ → ℕ) (k : ℕ), par (nod x (k + 1)) = nod x k := fun x k => par_pair _ _
  have h2 : ∀ (x : ℕ → ℕ) (k : ℕ), idx (nod x (k + 1)) = x k := fun x k => idx_pair _ _
  induction k with
  | zero =>
    rw [bt_first (h0 (cons i s) 0) (h1 (cons i s) 0), h2, ite_eq_left (show cons i s 0 ≤ 2 from hi)]
    rfl
  | succ k ih =>
    have h3 : par (nod (cons i s) (k + 1 + 1)) ≠ 0 := by
      rw [h1]
      exact h0 _ _
    rw [bt_later (h0 (cons i s) (k + 1)) h3, h1, h2, ih]
    rfl

/-- All predecessors are born before. -/
theorem bt_iterate_le (k t : ℕ) : bt (par^[k] t) ≤ bt t := by
  induction k generalizing t with
  | zero => exact le_rfl
  | succ k ih => exact (ih (par t)).trans (bt_par_le t)

theorem good_congr {S S' : ℕ → Bool} {n t : ℕ} (h : ∀ i, bt i ≤ n → S i = S' i) (ht : bt t ≤ n) :
    Good S t ↔ Good S' t := forall_congr' fun k => by rw [h _ ((bt_iterate_le k t).trans ht)]

/-! ### Labels and maps -/

/-- The nodes at the time `n`. -/
abbrev Nd (n : ℕ) : Type := {t : ℕ // bt t ≤ n}

noncomputable instance (n : ℕ) : Fintype (Nd n) := (finite_bt n).fintype

/-- The labels at the time `n`. -/
abbrev Vt (n : ℕ) : Type := Nd n × Bool

/-- The node at the time `n` that belongs to the node `t`, `bt t ≤ n + 1`. -/
def nd (n t : ℕ) : ℕ := if bt t ≤ n then t else par t

theorem nd_le {n t : ℕ} (ht : bt t ≤ n + 1) : bt (nd n t) ≤ n := by
  unfold nd
  split_ifs with h
  · exact h
  · have h0 : t ≠ 0 := fun h0 => h (by rw [h0, bt_zero]; exact Nat.zero_le n)
    exact Nat.le_of_lt_succ ((bt_par_lt h0).trans_le ht)

variable (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L]

/-- The map of the labels. -/
noncomputable def phi (S : ℕ → Bool) (n : ℕ) (α : Nd (n + 1) → Bool) : Un L (Vt (n + 1)) → Un L (Vt n)
  | Un.el a => Un.el a
  | Un.br v => if Good S v.1.1 then
      Un.br (⟨nd n v.1.1, nd_le v.1.2⟩, if bt (nd n v.1.1) = n then false else xor v.2 (α v.1)) else ⊥

/-- The map as an increasing map. -/
noncomputable def phiO (S : ℕ → Bool) (n : ℕ) (α : Nd (n + 1) → Bool) : Un L (Vt (n + 1)) →o Un L (Vt n) where
  toFun := phi L S n α
  monotone' z z' h := by
    cases z with
    | el a =>
      cases z' with
      | el b => exact h
      | br y =>
        change Un.el a ≤ phi L S n α (Un.br y)
        rw [Un.el_le_br.1 h]
        exact bot_le
    | br x =>
      cases z' with
      | el b =>
        change phi L S n α (Un.br x) ≤ Un.el b
        rw [Un.br_le_el.1 h]
        exact le_top
      | br y => exact le_of_eq (congrArg (fun x => phi L S n α (Un.br x)) (Un.br_le_br.1 h))

theorem phiO_bot (S : ℕ → Bool) (n : ℕ) (α : Nd (n + 1) → Bool) : phiO L S n α ⊥ = ⊥ := rfl

theorem phiO_top (S : ℕ → Bool) (n : ℕ) (α : Nd (n + 1) → Bool) : phiO L S n α ⊤ = ⊤ := rfl

theorem phiO_congr {S S' : ℕ → Bool} {n : ℕ} (h : ∀ i, bt i ≤ n + 1 → S i = S' i) : phiO L S n = phiO L S' n := by
  funext α
  refine OrderHom.ext _ _ (funext fun z => ?_)
  cases z with
  | el a => rfl
  | br v =>
    change phi L S n α (Un.br v) = phi L S' n α (Un.br v)
    unfold phi
    exact if_congr (good_congr h v.1.2) rfl rfl

end FinInv.TreeL
