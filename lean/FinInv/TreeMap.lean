import FinInv.TreeRun
import FinInv.SpecTree

/-!
# The operator depends continuously on the set of nodes

The notation is that of `FinInv/TreeRun.lean`. This belongs to T. S. Tomar, "Operators with invariant subspaces do not
form a Borel set", Section 8.

* `emt S`: the limit space of the run for `S` is `ℓ²`, by `exists_emt_of` (`FinInv/TreeTower.lean`). `fT S`: the
  operator.
* `AtQ q A`: the operator `A` on `ℓ²` acts on the copies of the space of the state `q` as the operator of `q`, and it
  is `0` on the later rows. `AtQ.unique`: there is at most one such operator. `atQ_st`: the operator `Ŝ_n` for `S` has
  this property for the state `sts S n`.
* `norm_fT_sub_le`: if `S` and `S'` contain the same numbers `≤ n`, then the two states at the time `n` are equal, and
  hence the operators `Ŝ_n` are equal. So the distance of `fT S` and `fT S'` is at most `2 · 2^{-n}`.
* `continuous_fT`: the map `fT` is continuous for the operator norm. `norm_fT_le`, `spectrum_fT`: its values are
  quasinilpotent contractions.
-/

namespace FinInv.Tree

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Space Classical Filter Topology

theorem two_le_card (S : ℕ → Bool) (n : ℕ) : 2 ≤ Fintype.card ((trun S).tw.K n) := by
  change 2 ≤ Fintype.card (Bool × (Fin (n + 1 + 1) → Bool))
  rw [Fintype.card_prod, Fintype.card_bool]
  exact Nat.le_mul_of_pos_right 2 Fintype.card_pos

theorem nonempty_κ (S : ℕ → Bool) (N : ℕ) : ∃ n ≥ N, Nonempty ((trun S).tw.κ n) := by
  refine ⟨2 * N + 1, by omega, ?_⟩
  obtain ⟨k, -⟩ := ((trun S).sp (2 * N + 1)).sub (by simp)
  exact ⟨k⟩

theorem exists_temt (S : ℕ → Bool) : ∃ e : Emt (trun S).tw ell2, ∀ n x, e.ι n x = (sts S n).d.ω 0 x :=
  exists_emt_of (𝒯 := (trun S).tw) (d := fun n => (sts S n).d) (trun_emb S) (two_le_card S) (nonempty_κ S)

/-- The limit space for `S`. -/
noncomputable def emt (S : ℕ → Bool) : Emt (trun S).tw ell2 := (exists_temt S).choose

/-- **The operator** for the set `S`. -/
noncomputable def fT (S : ℕ → Bool) : ell2 →L[ℂ] ell2 := (emt S).T

/-- The operator of the state `q` in all copies. -/
def AtQ {n : ℕ} (q : Q n) (A : ell2 →L[ℂ] ell2) : Prop :=
  (∀ j x, A (q.d.ω j x) = q.d.ω j (q.st.lv.S x)) ∧ ∀ i j, q.d.p ≤ i → A (bb i j) = 0

theorem AtQ.unique {n : ℕ} {q : Q n} {A B : ell2 →L[ℂ] ell2} (hA : AtQ q A) (hB : AtQ q B) : A = B :=
  ext_of q.d (fun j x => (hA.1 j x).trans (hB.1 j x).symm) fun i j h => (hA.2 i j h).trans (hB.2 i j h).symm

theorem atQ_st (S : ℕ → Bool) (n : ℕ) : AtQ (sts S n) ((emt S).st n) :=
  ⟨fun j x => st_ω (𝒯 := (trun S).tw) (d := fun n => (sts S n).d) (trun_emb S) (two_le_card S)
    (exists_temt S).choose_spec n j x, fun i j h => st_bb (𝒯 := (trun S).tw) (d := fun n => (sts S n).d) (trun_emb S)
    (two_le_card S) (nonempty_κ S) (exists_temt S).choose_spec n i j h⟩

/-- **The dependence on `S`.** -/
theorem norm_fT_sub_le {S S' : ℕ → Bool} {n : ℕ} (h : ∀ i ≤ n, S i = S' i) :
    ‖fT S - fT S'‖ ≤ 2 * (1 / 2) ^ n := by
  have h1 := atQ_st S' n
  rw [← sts_congr h] at h1
  have h2 := (atQ_st S n).unique h1
  have h3 := ((emt S).norm_T_sub_le n).trans ((trun S).tw.lam_le_pow n)
  have h4 := ((emt S').norm_T_sub_le n).trans ((trun S').tw.lam_le_pow n)
  rw [← h2] at h4
  have h5 := norm_sub_le ((emt S).T - (emt S).st n) ((emt S').T - (emt S).st n)
  rw [sub_sub_sub_cancel_right] at h5
  exact h5.trans (by linarith)

/-- **Continuity** for the operator norm. -/
theorem continuous_fT : Continuous fT := by
  refine continuous_iff_continuousAt.2 fun S => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).eventually_lt_const (half_pos hε)).exists
  have h1 : ∀ᶠ S' in 𝓝 S, ∀ i ∈ Finset.range (n + 1), S' i = S i := (Finset.eventually_all _).2 fun i _ =>
    (continuous_apply i).continuousAt.eventually_mem ((isOpen_discrete {S i}).mem_nhds rfl)
  filter_upwards [h1] with S' h2
  rw [dist_eq_norm]
  refine (norm_fT_sub_le fun i hi => h2 i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans_lt ?_
  linarith

theorem norm_fT_le (S : ℕ → Bool) : ‖fT S‖ ≤ 1 := (emt S).norm_T_le

theorem spectrum_fT (S : ℕ → Bool) : spectrum ℂ (fT S) = {0} := by
  refine (emt S).spectrum_eq isClosed_singleton rfl fun z hz ε hε N => ?_
  obtain ⟨n, hn, ⟨k⟩⟩ := nonempty_κ S N
  refine ⟨n, hn, k, ?_⟩
  rw [show (trun S).tw.ν n k = 0 from (trun S).tw.mem n k, show z = 0 from hz, sub_self, norm_zero]
  exact hε

end FinInv.Tree
