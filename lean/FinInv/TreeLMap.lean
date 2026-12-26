import FinInv.TreeLRun
import FinInv.TreeTower

/-!
# The operator for a set of nodes and a finite lattice

The notation is that of `FinInv/TreeLRun.lean`. This belongs to T. S. Tomar, "Operators with invariant subspaces do
not form a Borel set", Section 8. The proofs are those of `FinInv/TreeMap.lean`.

* `el L S`: the limit space of the run for `S` is `ℓ²`, by `exists_emt_of` (`FinInv/TreeTower.lean`). `fL L S`: the
  operator.
* `AtQ q A`: the operator `A` on `ℓ²` acts on the copies of the space of the state `q` as the operator of `q`, and it
  is `0` on the later rows. `AtQ.unique`: there is at most one such operator.
* `norm_fL_sub_le`: if `S` and `S'` contain the same nodes that are born up to the time `n`, then the distance of the
  two operators is at most `2 · 2^{-n}`. `isQn_fL`: so the map `fL L` is continuous for the operator norm, and its
  values are quasinilpotent contractions.
-/

namespace FinInv.TreeL

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Space FinInv.Gen FinInv.Tree Classical Filter Topology

section Unique

variable {P : Type} [Lattice P] [BoundedOrder P] [Fintype P] {n : ℕ}

/-- The operator of the state `q` in all copies. -/
def AtQ (q : LQ P n) (A : ell2 →L[ℂ] ell2) : Prop :=
  (∀ j x, A (q.d.ω j x) = q.d.ω j (q.st.lv.S x)) ∧ ∀ i j, q.d.p ≤ i → A (bb i j) = 0

theorem AtQ.unique {q : LQ P n} {A B : ell2 →L[ℂ] ell2} (hA : AtQ q A) (hB : AtQ q B) : A = B :=
  ext_of q.d (fun j x => (hA.1 j x).trans (hB.1 j x).symm) fun i j h => (hA.2 i j h).trans (hB.2 i j h).symm

end Unique

variable (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L]

theorem two_le_card (S : ℕ → Bool) (n : ℕ) : 2 ≤ Fintype.card ((gl L S).tw.K n) := by
  change 2 ≤ Fintype.card (Bool × (Nd (n + 1) → Bool))
  rw [Fintype.card_prod, Fintype.card_bool]
  exact Nat.le_mul_of_pos_right 2 Fintype.card_pos

theorem nonempty_κ (S : ℕ → Bool) (N : ℕ) : ∃ n ≥ N, Nonempty ((gl L S).tw.κ n) :=
  ⟨2 * N + 1, by omega, (spT L S (2 * N + 1)).sub (by simp)⟩

theorem exists_temt (S : ℕ → Bool) : ∃ e : Emt (gl L S).tw ell2, ∀ n x, e.ι n x = (sts L S n).d.ω 0 x :=
  exists_emt_of (𝒯 := (gl L S).tw) (d := fun n => (sts L S n).d) (gl_emb L S) (two_le_card L S) (nonempty_κ L S)

/-- The limit space for `S`. -/
noncomputable def el (S : ℕ → Bool) : Emt (gl L S).tw ell2 := (exists_temt L S).choose

/-- **The operator** for the set `S`. -/
noncomputable def fL (S : ℕ → Bool) : ell2 →L[ℂ] ell2 := (el L S).T

theorem atQ_st (S : ℕ → Bool) (n : ℕ) : AtQ (sts L S n) ((el L S).st n) :=
  ⟨fun j x => st_ω (𝒯 := (gl L S).tw) (d := fun n => (sts L S n).d) (gl_emb L S) (two_le_card L S)
    (exists_temt L S).choose_spec n j x, fun i j h => st_bb (𝒯 := (gl L S).tw) (d := fun n => (sts L S n).d)
    (gl_emb L S) (two_le_card L S) (nonempty_κ L S) (exists_temt L S).choose_spec n i j h⟩

/-- **The dependence on `S`.** -/
theorem norm_fL_sub_le {S S' : ℕ → Bool} {n : ℕ} (h : ∀ i, bt i ≤ n → S i = S' i) :
    ‖fL L S - fL L S'‖ ≤ 2 * (1 / 2) ^ n := by
  have h1 := atQ_st L S' n
  rw [← sts_congr L h] at h1
  have h2 := (atQ_st L S n).unique h1
  have h3 := ((el L S).norm_T_sub_le n).trans ((gl L S).tw.lam_le_pow n)
  have h4 := ((el L S').norm_T_sub_le n).trans ((gl L S').tw.lam_le_pow n)
  rw [← h2] at h4
  have h5 := norm_sub_le ((el L S).T - (el L S).st n) ((el L S').T - (el L S).st n)
  rw [sub_sub_sub_cancel_right] at h5
  exact h5.trans (by linarith)

/-- **Continuity** for the operator norm. -/
theorem continuous_fL : Continuous (fL L) := by
  refine continuous_iff_continuousAt.2 fun S => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).eventually_lt_const (half_pos hε)).exists
  have h1 : ∀ᶠ S' in 𝓝 S, ∀ i ∈ (finite_bt n).toFinset, S' i = S i := (Finset.eventually_all _).2 fun i _ =>
    (continuous_apply i).continuousAt.eventually_mem ((isOpen_discrete {S i}).mem_nhds rfl)
  filter_upwards [h1] with S' h2
  rw [dist_eq_norm]
  refine (norm_fL_sub_le L fun i hi => h2 i ((finite_bt n).mem_toFinset.2 hi)).trans_lt ?_
  linarith

theorem spectrum_fL (S : ℕ → Bool) : spectrum ℂ (fL L S) = {0} := by
  refine (el L S).spectrum_eq isClosed_singleton rfl fun z hz ε hε N => ?_
  obtain ⟨n, hn, ⟨k⟩⟩ := nonempty_κ L S N
  refine ⟨n, hn, k, ?_⟩
  rw [show (gl L S).tw.ν n k = 0 from (gl L S).tw.mem n k, show z = 0 from hz, sub_self, norm_zero]
  exact hε

/-- **The map** into the quasinilpotent contractions. -/
theorem isQn_fL : IsQn (fL L) := ⟨continuous_fL L, fun S => ⟨(el L S).norm_T_le, spectrum_fL L S⟩⟩

end FinInv.TreeL
