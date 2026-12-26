import FinInv.SpaceRun
import Mathlib.Data.Nat.Pairing

/-!
# The labels and the maps for a set of nodes

This belongs to T. S. Tomar, "Operators with invariant subspaces do not form a Borel set", Section 2. The nodes are the
natural numbers, as in `FinInv/SpecTree.lean`. The node `t` is *born* at the time `t`.

* `par t`: the predecessor of `t ≠ 0`. `Good S t`: the node `t` and all nodes from which one gets to `t` belong to `S`.
* `Vt n`: the labels at the time `n`. Every node `t ≤ n` has two labels `(t, false)` and `(t, true)`. The set `Vt n`
  does not depend on `S`. In the paper there are only labels for the nodes of the given tree, and a node has only one
  label when it is born.
* `phi S n α`: the map of the lattice `Vt (n + 1) ∪ {0, 1}` into `Vt n ∪ {0, 1}` for `α : Fin (n + 2) → Bool`. The
  labels of a node that is not good are mapped to `0`. Let `t` be good, and let `s = nd n t` be `t` or, if
  `t = n + 1`, its predecessor. If `s = n`, that is, if `s` has just been born, then both labels of `t` are mapped to
  `(s, false)`. Otherwise `(t, b)` is mapped to `(s, b)` or `(s, !b)`, according to the value `α t`.
* `phi_congr`: the maps depend only on the numbers `≤ n + 1` in `S`. `sys S`: the sequence of lattices and maps.
-/

namespace FinInv.Tree

open FinInv.CompLat FinInv.Space Classical

/-- The predecessor of a node. -/
def par (t : ℕ) : ℕ := (Nat.unpair (t - 1)).1

theorem par_lt {t : ℕ} (ht : 0 < t) : par t < t :=
  lt_of_le_of_lt (Nat.unpair_left_le _) (Nat.sub_lt ht one_pos)

theorem par_le (t : ℕ) : par t ≤ t := (Nat.unpair_left_le _).trans (Nat.sub_le _ _)

theorem par_pair (p i : ℕ) : par (Nat.pair p i + 1) = p := by
  unfold par
  rw [Nat.add_sub_cancel, Nat.unpair_pair]

/-- The node and all its predecessors belong to `S`. -/
def Good (S : ℕ → Bool) (t : ℕ) : Prop := ∀ k, S (par^[k] t) = true

theorem Good.par {S : ℕ → Bool} {t : ℕ} (h : Good S t) : Good S (par t) := fun k => h (k + 1)

theorem iterate_par_le (k t : ℕ) : par^[k] t ≤ t := by
  induction k generalizing t with
  | zero => exact le_rfl
  | succ k ih => exact (ih (par t)).trans (par_le t)

theorem good_congr {S S' : ℕ → Bool} {t : ℕ} (h : ∀ i ≤ t, S i = S' i) : Good S t ↔ Good S' t :=
  forall_congr' fun k => by rw [h _ (iterate_par_le k t)]

/-- The labels. -/
abbrev Vt (n : ℕ) : Type := Fin (n + 1) × Bool

/-- The node at the time `n` that belongs to the node `t ≤ n + 1`. -/
def nd (n t : ℕ) : ℕ := if t ≤ n then t else par t

theorem nd_lt (n : ℕ) (t : Fin (n + 1 + 1)) : nd n t < n + 1 := by
  unfold nd
  split_ifs with h
  · exact Nat.lt_succ_of_le h
  · exact (par_lt (lt_of_le_of_lt (Nat.zero_le n) (not_le.1 h))).trans_le (Nat.le_of_lt_succ t.2)

/-- The map of the labels. -/
noncomputable def phi (S : ℕ → Bool) (n : ℕ) (α : Fin (n + 1 + 1) → Bool) : KX (Vt (n + 1)) → KX (Vt n)
  | Sum.inl v => if Good S v.1 then
      kin (⟨nd n v.1, nd_lt n v.1⟩, if nd n v.1 = n then false else xor v.2 (α v.1)) else kbot
  | Sum.inr b => Sum.inr b

theorem phi_bot (S : ℕ → Bool) (n : ℕ) (α : Fin (n + 1 + 1) → Bool) : phi S n α kbot = kbot := rfl

theorem phi_top (S : ℕ → Bool) (n : ℕ) (α : Fin (n + 1 + 1) → Bool) : phi S n α ktop = ktop := rfl

theorem phi_congr {S S' : ℕ → Bool} {n : ℕ} (h : ∀ i ≤ n + 1, S i = S' i) : phi S n = phi S' n := by
  funext α v
  rcases v with v | b
  · have h1 : Good S v.1 ↔ Good S' v.1 := good_congr fun i hi => h i (hi.trans (Nat.le_of_lt_succ v.1.2))
    unfold phi
    exact if_congr h1 rfl rfl
  · rfl

/-- The map as an increasing map. -/
noncomputable def phiO (S : ℕ → Bool) (n : ℕ) (α : Fin (n + 1 + 1) → Bool) : KX (Vt (n + 1)) →o KX (Vt n) where
  toFun := phi S n α
  monotone' x y hxy := by
    rcases hxy with h | h | h
    · rw [h]
    · rw [h, phi_bot]
      exact kbot_le _
    · rw [h, phi_top]
      exact le_ktop _

theorem phiO_congr {S S' : ℕ → Bool} {n : ℕ} (h : ∀ i ≤ n + 1, S i = S' i) : phiO S n = phiO S' n :=
  funext fun α => OrderHom.ext _ _ (congrFun (phi_congr h) α)

/-- The lattices and the maps for the set `S`. -/
noncomputable def sys (S : ℕ → Bool) : Sys where
  V := Vt
  A n := Fin (n + 1 + 1) → Bool
  φ := phiO S
  φ_bot _ _ := rfl
  φ_top _ _ := rfl

end FinInv.Tree
