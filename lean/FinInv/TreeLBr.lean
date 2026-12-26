import FinInv.TreeLLaw
import FinInv.GenLThr
import FinInv.TreeDesc

/-!
# The labels of an infinite branch

The notation is that of `FinInv/TreeLLaw.lean` and `FinInv/GenLThr.lean`. Let `x` be an infinite branch of `S`, that
is, `x ∈ Brs S`, with the nodes `nod x 0, nod x 1, …`.

* `par_nod`, `good_nod`, `bt_nod_lt`: the node `nod x k` is the predecessor of `nod x (k + 1)`, all these nodes are
  good, and their birth times increase.
* `rho x n`: the last node of `x` that is born up to the time `n`. `rn_nod`: it is `rn n (nod x k)` for every `k` such
  that `nod x k` is born at the time `n` or later. `rn_rho`, `rho_birth`.
* `brs x`: the thread of the branch in the sense of `FinInv/GenLThr.lean`. At the time `n` it contains the two labels of
  `rho x n`, but only the label `(rho x n, false)` if this node is born at the time `n`. The latter is the case for
  infinitely many `n` (`brI_birth`). `els a`: the thread of an element `a ∈ L`, which contains only `a` at all times.
* `exists_ne`: two different branches have different nodes at all late times. So their labels are different.
-/

set_option linter.unusedSectionVars false

namespace FinInv.TreeL

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Gen FinInv.Tree Classical Polynomial

/-! ### The nodes of a sequence -/

theorem par_nod (x : ℕ → ℕ) (k : ℕ) : par (nod x (k + 1)) = nod x k := par_pair _ _

theorem nod_eq_zz (x : ℕ → ℕ) (k : ℕ) : nod x k = zz x k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun p => Nat.pair p (x k) + 1) ih

theorem nod_inj {x x' : ℕ → ℕ} {k k' : ℕ} (h : nod x k = nod x' k') : k = k' ∧ ∀ i < k, x i = x' i := by
  rw [nod_eq_zz, nod_eq_zz] at h
  exact zz_inj h

theorem bt_nod_lt (x : ℕ → ℕ) (k : ℕ) : bt (nod x k) < bt (nod x (k + 1)) := by
  have h := bt_par_lt (t := nod x (k + 1)) (Nat.succ_ne_zero _)
  rwa [par_nod] at h

theorem le_bt_nod (x : ℕ → ℕ) (k : ℕ) : k ≤ bt (nod x k) := (strictMono_nat_of_lt_succ (bt_nod_lt x)).le_apply

/-- The last node of `x` that is born up to the time `n`. -/
noncomputable def rho (x : ℕ → ℕ) (n : ℕ) : ℕ := rn n (nod x n)

theorem rn_nod_mono (x : ℕ → ℕ) {n k l : ℕ} (hn : n ≤ bt (nod x k)) (h : k ≤ l) :
    rn n (nod x l) = rn n (nod x k) := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ l h ih =>
    have h1 : bt (nod x k) ≤ bt (nod x l) := (strictMono_nat_of_lt_succ (bt_nod_lt x)).monotone h
    rw [rn_of_lt ((hn.trans h1).trans_lt (bt_nod_lt x l)), par_nod, ih]

/-- **The node at the time `n`.** -/
theorem rn_nod (x : ℕ → ℕ) {n k : ℕ} (hn : n ≤ bt (nod x k)) : rn n (nod x k) = rho x n := by
  rcases le_total k n with h | h
  · exact (rn_nod_mono x hn h).symm
  · exact rn_nod_mono x (le_bt_nod x n) h

theorem bt_rho_le (x : ℕ → ℕ) (n : ℕ) : bt (rho x n) ≤ n := bt_rn_le _ _

theorem rn_rho (x : ℕ → ℕ) {n m : ℕ} (h : n ≤ m) : rn n (rho x m) = rho x n := by
  unfold rho
  rw [rn_rn h]
  exact rn_nod x (h.trans (le_bt_nod x m))

theorem rho_birth (x : ℕ → ℕ) (k : ℕ) : rho x (bt (nod x k)) = nod x k := by
  rw [← rn_nod x (le_refl (bt (nod x k))), rn_of_le le_rfl]

/-- The node at the time `n` is an initial segment. -/
theorem exists_rn_nod (x : ℕ → ℕ) (n k : ℕ) : ∃ i, rn n (nod x k) = nod x i := by
  induction k with
  | zero => exact ⟨0, rn_of_le (by rw [show nod x 0 = 0 from rfl, bt_zero]; exact Nat.zero_le n)⟩
  | succ k ih =>
    rcases le_or_gt (bt (nod x (k + 1))) n with h | h
    · exact ⟨k + 1, rn_of_le h⟩
    · rw [rn_of_lt h, par_nod]
      exact ih

/-- **Different branches** have different nodes at all late times. -/
theorem exists_ne {x y : ℕ → ℕ} (h : x ≠ y) : ∃ T, ∀ n ≥ T, rho x n ≠ rho y n := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have key : ∀ {x y : ℕ → ℕ}, x j ≠ y j → bt (nod x (j + 1)) ≤ bt (nod y (j + 1)) →
      ∀ n ≥ bt (nod y (j + 1)), rho x n ≠ rho y n := fun {x y} hxy hle n hn he => by
    have h1 : nod x (j + 1) = rn (bt (nod x (j + 1))) (nod y (j + 1)) := by
      rw [rn_nod y hle, ← rn_rho y (hle.trans hn), ← he, rn_rho x (hle.trans hn), rho_birth]
    obtain ⟨i, hi⟩ := exists_rn_nod y (bt (nod x (j + 1))) (j + 1)
    rw [hi] at h1
    exact hxy ((nod_inj h1).2 j (Nat.lt_succ_self j))
  rcases le_total (bt (nod x (j + 1))) (bt (nod y (j + 1))) with h1 | h1
  · exact ⟨_, key hj h1⟩
  · exact ⟨_, fun n hn he => key (Ne.symm hj) h1 n hn he.symm⟩

/-- **The nodes of a branch** are good. -/
theorem good_nod {S : ℕ → Bool} {x : ℕ → ℕ} (hx : x ∈ Brs S) (k : ℕ) : Good S (nod x k) := by
  induction k with
  | zero =>
    have h1 : ∀ j, par^[j] 0 = 0 := fun j => Nat.le_zero.1 (iterate_par_le j 0)
    intro j
    rw [show nod x 0 = 0 from rfl, h1]
    exact hx 0
  | succ k ih =>
    intro j
    cases j with
    | zero => exact hx (k + 1)
    | succ j =>
      rw [Function.iterate_succ_apply, par_nod]
      exact ih j

theorem good_rho {S : ℕ → Bool} {x : ℕ → ℕ} (hx : x ∈ Brs S) (n : ℕ) : Good S (rho x n) := good_rn n (good_nod hx n)

/-! ### The threads -/

variable (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L] {S : ℕ → Bool}

/-- The labels of a branch at the time `n`. -/
def brI (S : ℕ → Bool) (x : ℕ → ℕ) (n : ℕ) : Set ((gl L S).P n) :=
  {a | ∃ β, (bt (rho x n) = n → β = false) ∧ a = lab L S n (rho x n) (bt_rho_le x n) β}

/-- **At a birth** there is only one label. -/
theorem brI_birth (S : ℕ → Bool) (x : ℕ → ℕ) (k : ℕ) :
    brI L S x (bt (nod x k)) = {lab L S (bt (nod x k)) (nod x k) le_rfl false} := by
  have h1 := rho_birth x k
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨false, fun _ => rfl, lab_congr L S _ _ h1.symm rfl⟩, ?_⟩
  rintro a ⟨β, hβ, rfl⟩
  exact lab_congr L S _ _ h1 (hβ (congrArg bt h1))

/-- **The thread of a branch.** -/
noncomputable def brs (x : ↥(Brs S)) : ST (gl L S) where
  I := brI L S x
  ne n := ⟨_, false, fun _ => rfl, rfl⟩
  step n α a ha := by
    obtain ⟨β, -, rfl⟩ := ha
    have h1 : nd n (rho x (n + 1)) = rho x n := by
      rw [nd_eq_rn (bt_rho_le _ _)]
      exact rn_rho _ (Nat.le_succ n)
    refine ⟨if bt (nd n (rho x (n + 1))) = n then false else xor β (bit L S α (rho x (n + 1)) (bt_rho_le _ _)),
      fun h => ite_eq_left (by rw [h1]; exact h), ?_⟩
    exact (phi_good L S (bt_rho_le _ _) β α (good_rho x.2 _)).trans (lab_congr L S _ _ h1 rfl)
  sing N := ⟨bt (nod x N), le_bt_nod x N, _, brI_birth L S x N⟩

/-- **The thread of an element of `L`.** -/
noncomputable def els (S : ℕ → Bool) (a : L) : ST (gl L S) where
  I n := {ell L S n a}
  ne n := ⟨_, rfl⟩
  step n α b hb := by
    rw [Set.mem_singleton_iff.1 hb]
    rfl
  sing N := ⟨N, le_rfl, _, rfl⟩

end FinInv.TreeL
