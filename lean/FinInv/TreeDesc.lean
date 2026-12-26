import FinInv.SpecTree

/-!
# The sets with an infinite branch do not form a Borel set

`branch_hard : stmt_branch_hard` and `branch_not_borel : stmt_branch` of `FinInv/SpecTree.lean`.

* `zz x k`: the node of the finite sequence `(x 0, …, x (k - 1))`. `zz_inj`: it determines `k` and these numbers.
* `code y k t`: a number that determines `k`, the initial segment `(y 0, …, y (k - 1))` and `t`.
* `exists_code`: for every analytic set `A` there is a set `s` of natural numbers such that `y ∈ A` if and only if
  there is `x` with `code y k (zz x k) ∈ s` for all `k`. If `A` is the range of the continuous map `h`, let `s`
  consist of the numbers `code (h x) k (zz x k)`. Suppose that `code y k (zz x k) ∈ s` for all `k`. Then for every `k`
  there is `x'` that agrees with `x` up to `k` such that `h x'` agrees with `y` up to `k`. Since `h` is continuous,
  `h x = y`.
* `red y s`: the set of the nodes `t = zz x k` with `code y k t ∈ s`. It depends continuously on `(y, s)`, and it
  contains an infinite branch if and only if there is `x` with `code y k (zz x k) ∈ s` for all `k` (`branch_red`).
* `branch_not_borel`: the diagonal argument. If the set in question were a Borel set, then `{y : red y y contains no
  infinite branch}` would be a Borel set, and hence analytic. For the set `s` in `exists_code` one gets a contradiction
  for `y = s`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Tree

open MeasureTheory Filter Topology Classical

/-! ### Nodes -/

/-- The node of an initial segment. -/
def zz (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.pair (zz x k) (x k) + 1

theorem zz_inj {x x' : ℕ → ℕ} : ∀ {k k' : ℕ}, zz x k = zz x' k' → k = k' ∧ ∀ i < k, x i = x' i
  | 0, 0, _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | 0, _ + 1, h => absurd h.symm (Nat.succ_ne_zero _)
  | _ + 1, 0, h => absurd h (Nat.succ_ne_zero _)
  | k + 1, k' + 1, h => by
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 (Nat.succ.inj h)
    obtain ⟨rfl, h3⟩ := zz_inj h1
    refine ⟨rfl, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h4 | rfl
    exacts [h3 i h4, h2]

section Codes

variable {α : Type} [Encodable α]

/-- The code of an initial segment and a number. -/
def code (y : ℕ → α) (k t : ℕ) : ℕ := Encodable.encode ((List.ofFn fun i : Fin k => y i, t) : List α × ℕ)

theorem code_inj {y y' : ℕ → α} {k k' t t' : ℕ} (h : code y k t = code y' k' t') :
    k = k' ∧ (∀ i < k, y i = y' i) ∧ t = t' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Encodable.encode_injective h)
  have h3 : k = k' := by
    have h4 := congrArg List.length h1
    simpa only [List.length_ofFn] using h4
  subst h3
  exact ⟨rfl, fun i hi => congrFun (List.ofFn_injective h1) ⟨i, hi⟩, h2⟩

variable [TopologicalSpace α] [DiscreteTopology α]

/-- A sequence that agrees with `y` on longer and longer initial segments converges to `y`. -/
theorem tendsto_of_agree {β : Type} [TopologicalSpace β] {u : ℕ → ℕ → β} {y : ℕ → β} (h : ∀ k, ∀ i < k, u k i = y i) :
    Tendsto u atTop (𝓝 y) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i] with k hk
  exact (h k i hk).symm

/-- **Codes of analytic sets.** -/
theorem exists_code {A : Set (ℕ → α)} (hA : AnalyticSet A) :
    ∃ s : ℕ → Bool, ∀ y, y ∈ A ↔ ∃ x : ℕ → ℕ, ∀ k, s (code y k (zz x k)) = true := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨h, hh, rfl⟩
  · exact ⟨fun _ => false, fun y => ⟨fun h => absurd h (Set.notMem_empty y), fun ⟨_, h⟩ =>
      absurd (h 0) Bool.false_ne_true⟩⟩
  refine ⟨fun n => decide (∃ x k, n = code (h x) k (zz x k)), fun y => ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, fun k => decide_eq_true ⟨x, k, rfl⟩⟩
  · rintro ⟨x, hx⟩
    choose x' k' hx' using fun k => of_decide_eq_true (hx k)
    refine ⟨x, ?_⟩
    have h1 : ∀ k, (∀ i < k, h (x' k) i = y i) ∧ ∀ i < k, x' k i = x i := fun k => by
      obtain ⟨h2, h3, h4⟩ := code_inj (hx' k)
      exact ⟨fun i hi => (h3 i hi).symm, fun i hi => ((zz_inj h4).2 i hi).symm⟩
    exact tendsto_nhds_unique ((hh.tendsto x).comp (tendsto_of_agree fun k => (h1 k).2))
      (tendsto_of_agree fun k => (h1 k).1)

/-- The nodes whose codes belong to `s`. -/
noncomputable def red (y : ℕ → α) (s : ℕ → Bool) : ℕ → Bool := fun t =>
  decide (∃ (x : ℕ → ℕ) (k : ℕ), zz x k = t ∧ s (code y k t) = true)

theorem red_zz (y : ℕ → α) (s : ℕ → Bool) (x : ℕ → ℕ) (k : ℕ) : red y s (zz x k) = s (code y k (zz x k)) := by
  refine Bool.eq_iff_iff.2 ⟨fun h => ?_, fun h => decide_eq_true ⟨x, k, rfl, h⟩⟩
  obtain ⟨x', k', h1, h2⟩ := of_decide_eq_true h
  rwa [(zz_inj h1).1] at h2

theorem branch_red (y : ℕ → α) (s : ℕ → Bool) :
    Branch (red y s) ↔ ∃ x : ℕ → ℕ, ∀ k, s (code y k (zz x k)) = true := by
  constructor
  · rintro ⟨z, h0, h1, h2⟩
    choose x hx using h1
    have h3 : ∀ k, z k = zz x k := fun k => by
      induction k with
      | zero => exact h0
      | succ k ih => rw [hx, ih, zz]
    refine ⟨x, fun k => ?_⟩
    rw [← red_zz y s x k, ← h3]
    exact h2 k
  · rintro ⟨x, hx⟩
    exact ⟨zz x, rfl, fun k => ⟨x k, rfl⟩, fun k => by rw [red_zz]; exact hx k⟩

theorem continuous_code (k t : ℕ) : Continuous fun y : ℕ → α => code y k t := by
  have h1 : Continuous fun y : ℕ → α => fun i : Fin k => y i := continuous_pi fun i => continuous_apply _
  exact (continuous_of_discreteTopology (f := fun w : Fin k → α =>
    Encodable.encode ((List.ofFn w, t) : List α × ℕ))).comp h1

theorem continuous_red : Continuous fun p : (ℕ → α) × (ℕ → Bool) => red p.1 p.2 := by
  refine continuous_pi fun t => ?_
  by_cases h : ∃ (x : ℕ → ℕ) (k : ℕ), zz x k = t
  · obtain ⟨x, k, rfl⟩ := h
    simp only [red_zz]
    have h1 : Continuous fun q : ℕ × (ℕ → Bool) => q.2 q.1 :=
      continuous_prod_of_discrete_left.2 fun n => continuous_apply n
    exact h1.comp (((continuous_code k _).comp continuous_fst).prodMk continuous_snd)
  · have h1 : ∀ p : (ℕ → α) × (ℕ → Bool), red p.1 p.2 t = false := fun p =>
      decide_eq_false fun ⟨x, k, h2, _⟩ => h ⟨x, k, h2⟩
    simp only [h1]
    exact continuous_const

end Codes

/-- **The reduction of analytic sets.** -/
theorem branch_hard : stmt_branch_hard := by
  intro A hA
  obtain ⟨s, hs⟩ := exists_code hA
  exact ⟨fun y => red y s, continuous_red.comp (continuous_id.prodMk continuous_const), fun y => by
    rw [hs, branch_red]⟩

/-- **The sets with an infinite branch** do not form a Borel set. -/
theorem branch_not_borel : stmt_branch := by
  intro h
  have h : MeasurableSet {S | Branch S} := by rwa [BorelSpace.measurable_eq (α := ℕ → Bool)]
  have hc : Continuous fun y : ℕ → Bool => red y y := continuous_red.comp (continuous_id.prodMk continuous_id)
  have h1 : MeasurableSet {y : ℕ → Bool | ¬ Branch (red y y)} := (hc.measurable h).compl
  have _ : PolishSpace Bool := {
    toSecondCountableTopology := inferInstance
    toIsCompletelyMetrizableSpace := inferInstance }
  obtain ⟨s, hs⟩ := exists_code h1.analyticSet
  have h2 := hs s
  rw [← branch_red] at h2
  exact iff_not_self h2.symm

end FinInv.Tree
