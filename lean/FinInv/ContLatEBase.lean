import FinInv.SpecContLatE
import FinInv.ContLatOrder

/-!
# Representations on Banach spaces and continuity

* `basis_univ`: in a continuous lattice `L` the set of all elements is a basis.
* `lem_base : stmt_base`: a continuous lattice has a countable basis if and only if it has a countable join-dense
  subset.
* `weakdist`: **Lemma 12.1** (`lem:weakdist`). If `L` is meet-continuous and has a representation on a Banach space,
  then `inf_n sup_k a_{n,k} ≤ sup_f inf_n a_{n,f(n)}` for increasing sequences `(a_{n,k})_k`; the other
  inequality is clear.
* `continuous_of_representation`: (ii) implies (iii) in Theorem E.

The proofs follow T. S. Tomar, "Continuous lattices of invariant subspaces", version 3, Subsection 12.1. In `weakdist`
the elements `c_n = b ∧ a_{1,f(1)} ∧ … ∧ a_{n,f(n)}` and the vectors `x_n ∈ Y c_n` are constructed by a recursion on
pairs `(c, x)` with `x ∈ Y c` and `c ≤ b`.
-/

namespace FinInv.ContLat

open Filter Topology

universe u v

section Lattice

variable {L : Type u} [CompleteLattice L]

theorem basis_univ (hL : IsContinuousLattice L) : IsWayBelowBasis (Set.univ : Set L) := fun b => by
  have h1 : {a : L | a ∈ Set.univ ∧ WayBelow a b} = {a | WayBelow a b} := Set.ext fun a => by simp
  rw [h1]
  exact ⟨⟨⊥, bot_wayBelow b⟩, directedOn_wayBelow b, hL b⟩

/-- The suprema of the finite subsets of a set are directed, with the same supremum. -/
theorem directedOn_finite_sSup (V : Set L) : DirectedOn (· ≤ ·) (sSup '' {t : Set L | t.Finite ∧ t ⊆ V}) := by
  rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩ _ ⟨t', ⟨h3, h4⟩, rfl⟩
  exact ⟨_, ⟨t ∪ t', ⟨h1.union h3, Set.union_subset h2 h4⟩, rfl⟩, sSup_le_sSup Set.subset_union_left,
    sSup_le_sSup Set.subset_union_right⟩

theorem le_sSup_finite (V : Set L) : sSup V ≤ sSup (sSup '' {t : Set L | t.Finite ∧ t ⊆ V}) :=
  sSup_le fun v hv => le_sSup ⟨{v}, ⟨Set.finite_singleton v, Set.singleton_subset_iff.2 hv⟩, sSup_singleton⟩

/-- **Lemma 12.2.** -/
theorem lem_base : stmt_base.{u} := by
  intro L _ hL
  constructor
  · rintro ⟨B, hBc, hB⟩
    exact ⟨B, hBc, fun b => ⟨_, fun a ha => ha.1, (hB b).2.2⟩⟩
  · rintro ⟨U, hUc, hU⟩
    refine ⟨sSup '' {t : Set L | t.Finite ∧ t ⊆ U}, (Set.countable_ofPred_finite_subset hUc).image _, fun b =>
      ⟨⟨⊥, ⟨∅, ⟨Set.finite_empty, Set.empty_subset U⟩, sSup_empty⟩, bot_wayBelow b⟩, ?_, fun a ha => ha.2.le, ?_⟩⟩
    · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
      obtain ⟨⟨t, ⟨h1, h2⟩, rfl⟩, ⟨t', ⟨h3, h4⟩, rfl⟩⟩ := And.intro hx hy
      refine ⟨sSup (t ∪ t'), ⟨⟨t ∪ t', ⟨h1.union h3, Set.union_subset h2 h4⟩, rfl⟩, ?_⟩,
        sSup_le_sSup Set.subset_union_left, sSup_le_sSup Set.subset_union_right⟩
      rw [sSup_union]
      exact hx'.sup hy'
    · intro c hc
      refine (hL b).2 fun a ha => ?_
      obtain ⟨a', -, h1, h2⟩ := exists_between (basis_univ hL) ha
      obtain ⟨V, hVU, hV⟩ := hU a'
      obtain ⟨_, ⟨t, ⟨h3, h4⟩, rfl⟩, h5⟩ := h1 (sSup '' {t : Set L | t.Finite ∧ t ⊆ V})
        ⟨_, ∅, ⟨Set.finite_empty, Set.empty_subset V⟩, rfl⟩ (directedOn_finite_sSup V)
        (hV.sSup_eq.ge.trans (le_sSup_finite V))
      have h6 : sSup t ≤ a' := sSup_le fun x hx => hV.1 (h4 hx)
      exact h5.trans (hc ⟨⟨t, ⟨h3, h4.trans hVU⟩, rfl⟩, h2.mono h6 le_rfl⟩)

end Lattice

section Representation

variable {L : Type u} [CompleteLattice L] {X : Type v} [NormedAddCommGroup X] [NormedSpace ℂ X] {Y : L → Submodule ℂ X}

/-- One step: if `c ≤ sup_k a_k` for an increasing sequence, the vectors of `Y c` are limits of vectors of the
`Y (c ∧ a_k)`. -/
theorem exists_close (hM : IsMeetContinuous L) (hY : IsRepresentation Y) {a : ℕ → L} (ha : Monotone a) {c : L}
    (hc : c ≤ ⨆ k, a k) {x : X} (hx : x ∈ Y c) {δ : ℝ} (hδ : 0 < δ) : ∃ k, ∃ x' ∈ Y (c ⊓ a k), ‖x' - x‖ < δ := by
  have hdir : DirectedOn (· ≤ ·) (Set.range a) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨_, ⟨max i j, rfl⟩, ha (le_max_left i j), ha (le_max_right i j)⟩
  have h1 : c = sSup (Set.range fun k => c ⊓ a k) := by
    have h2 := hM c (Set.range a) (Set.range_nonempty a) hdir
    rw [sSup_range, iSup_range] at h2
    rw [sSup_range, ← h2]
    exact (inf_eq_left.2 hc).symm
  have h3 : Y c = (⨆ k, Y (c ⊓ a k)).topologicalClosure := by
    conv_lhs => rw [h1]
    rw [hY.sup _ (Set.range_nonempty _), iSup_range]
  rw [h3] at hx
  obtain ⟨x', hx', h4⟩ := Metric.mem_closure_iff.1
    (show x ∈ closure ((⨆ k, Y (c ⊓ a k) : Submodule ℂ X) : Set X) from hx) δ hδ
  have hmono : Monotone fun k => Y (c ⊓ a k) := fun i j hij =>
    (hY.le_iff _ _).2 (inf_le_inf_left c (ha hij))
  obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).1 hx'
  exact ⟨k, x', hk, by rwa [← dist_eq_norm, dist_comm]⟩

/-- **Lemma 12.1** (`lem:weakdist`): the inequality `≤`. The other one holds in every complete lattice. -/
theorem weakdist [CompleteSpace X] (hM : IsMeetContinuous L) (hY : IsRepresentation Y) (a : ℕ → ℕ → L)
    (ha : ∀ n, Monotone (a n)) : ⨅ n, ⨆ k, a n k ≤ ⨆ f : ℕ → ℕ, ⨅ n, a n (f n) := by
  set b := ⨅ n, ⨆ k, a n k with hb
  set c := ⨆ f : ℕ → ℕ, ⨅ n, a n (f n) with hc
  rw [← hY.le_iff]
  intro x hx
  have key : x ∈ closure (Y c : Set X) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    -- the recursion
    let St := {p : L × X // p.2 ∈ Y p.1 ∧ p.1 ≤ b}
    have hstep : ∀ (n : ℕ) (s : St), ∃ k, ∃ x' ∈ Y (s.1.1 ⊓ a n k), ‖x' - s.1.2‖ < ε / 4 * (1 / 2) ^ n := fun n s =>
      exists_close hM hY (ha n) (s.2.2.trans (iInf_le _ n)) s.2.1 (by positivity)
    choose k nx hnx hnx' using hstep
    let s : ℕ → St := fun n => Nat.rec (motive := fun _ => St) ⟨(b, x), hx, le_rfl⟩
      (fun n s => ⟨(s.1.1 ⊓ a n (k n s), nx n s), hnx n s, inf_le_left.trans s.2.2⟩) n
    let f : ℕ → ℕ := fun n => k n (s n)
    have hs : ∀ n, (s (n + 1)).1.1 = (s n).1.1 ⊓ a n (f n) := fun _ => rfl
    have hanti : Antitone fun n => (s n).1.1 := antitone_nat_of_succ_le fun n => (hs n).le.trans inf_le_left
    have hdist : ∀ n, dist (s n).1.2 (s (n + 1)).1.2 ≤ ε / 4 * (1 / 2) ^ n := fun n => by
      rw [dist_comm, dist_eq_norm]
      exact (hnx' n (s n)).le
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2 : ℝ) _ (by norm_num) hdist)
    have hyn : ∀ n, y ∈ Y (s n).1.1 := fun n => by
      refine (hY.closed _).mem_of_tendsto hy ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      exact (hY.le_iff _ _).2 (hanti hm) (s m).2.1
    have hye : y ∈ Y (⨅ n, (s n).1.1) := by
      have h1 := hY.inf (Set.range fun n => (s n).1.1) (Set.range_nonempty _)
      rw [sInf_range, iInf_range] at h1
      rw [h1, Submodule.mem_iInf]
      exact hyn
    have hec : ⨅ n, (s n).1.1 ≤ c := by
      refine le_trans (le_iInf fun n => ?_) (le_iSup (fun f : ℕ → ℕ => ⨅ n, a n (f n)) f)
      exact (iInf_le _ (n + 1)).trans ((hs n).le.trans inf_le_right)
    refine ⟨y, (hY.le_iff _ _).2 hec hye, ?_⟩
    have h1 := dist_le_of_le_geometric_of_tendsto₀ (1 / 2 : ℝ) _ (by norm_num) hdist hy
    have h2 : (s 0).1.2 = x := rfl
    rw [h2] at h1
    have h3 : ε / 4 / (1 - 1 / 2) = ε / 2 := by ring
    rw [h3] at h1
    linarith
  rwa [(hY.closed c).closure_eq] at key

/-- If `u` is not way below `b`, then `b` is the supremum of an increasing sequence none of whose terms is above `u`. -/
theorem exists_seq_of_not_wayBelow (hM : IsMeetContinuous L) {U : Set L} (hUc : U.Countable) (hU : IsJoinDense U)
    {u b : L} (h : ¬ WayBelow u b) : ∃ s : ℕ → L, Monotone s ∧ ⨆ k, s k = b ∧ ∀ k, ¬ u ≤ s k := by
  unfold WayBelow at h
  push Not at h
  obtain ⟨D, hD, hD', hbD, huD⟩ := h
  obtain ⟨d₀, hd₀⟩ := hD
  -- the elements of `U` below some element of `D`
  set A : Set L := insert ⊥ {v | v ∈ U ∧ ∃ d ∈ D, v ≤ d} with hA
  have hAc : A.Countable := (hUc.mono fun _ hv => hv.1).insert ⊥
  obtain ⟨v, hv⟩ := hAc.exists_eq_range ⟨⊥, Set.mem_insert _ _⟩
  have hvD : ∀ k, ∃ d ∈ D, v k ≤ d := fun k => by
    have h1 : v k ∈ A := by rw [hv]; exact ⟨k, rfl⟩
    rcases Set.mem_insert_iff.1 h1 with h2 | h2
    · exact ⟨d₀, hd₀, by rw [h2]; exact bot_le⟩
    · exact h2.2
  have hstep : ∀ (k : ℕ) (d : D), ∃ d' : D, (d : L) ≤ d' ∧ v k ≤ d' := fun k d => by
    obtain ⟨d₁, h1, h2⟩ := hvD k
    obtain ⟨d₂, h3, h4, h5⟩ := hD' d d.2 d₁ h1
    exact ⟨⟨d₂, h3⟩, h4, h2.trans h5⟩
  choose nx hnx1 hnx2 using hstep
  let d : ℕ → D := fun n => Nat.rec (motive := fun _ => D) ⟨d₀, hd₀⟩ (fun n d => nx n d) n
  have hdm : Monotone fun k => (d k : L) := monotone_nat_of_le_succ fun k => hnx1 k (d k)
  have hsup : b ≤ ⨆ k, (d k : L) := by
    refine hbD.trans (sSup_le fun e he => ?_)
    obtain ⟨V, hVU, hV⟩ := hU e
    refine hV.2 fun w hw => ?_
    have h1 : w ∈ A := Set.mem_insert_of_mem _ ⟨hVU hw, e, he, hV.1 hw⟩
    rw [hv] at h1
    obtain ⟨k, rfl⟩ := h1
    exact (hnx2 k (d k)).trans (le_iSup (fun k => (d k : L)) (k + 1))
  refine ⟨fun k => b ⊓ d k, fun i j hij => inf_le_inf_left b (hdm hij), ?_, fun k hk => huD _ (d k).2
    (hk.trans inf_le_right)⟩
  have h1 := hM b (Set.range fun k => (d k : L)) (Set.range_nonempty _) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨_, ⟨max i j, rfl⟩, hdm (le_max_left i j), hdm (le_max_right i j)⟩)
  rw [sSup_range, iSup_range] at h1
  rw [← h1]
  exact inf_eq_left.2 hsup

/-- **Theorem E, (ii) implies (iii).** -/
theorem continuous_of_representation [CompleteSpace X] (hM : IsMeetContinuous L) (hU : HasCountableJoinDense L)
    (hY : IsRepresentation Y) : IsContinuousLattice L := by
  obtain ⟨U, hUc, hU⟩ := hU
  refine fun b => ⟨fun _ ha => ha.le, fun c hc => ?_⟩
  set U₀ : Set L := {u | u ∈ U ∧ ¬ WayBelow u b} with hU₀
  -- the elements of `U ∖ U₀` are below `c`
  have hUc' : ∀ u ∈ U, u ∉ U₀ → u ≤ c := fun u hu hu' => by
    have h1 : WayBelow u b := by
      by_contra h2
      exact hu' ⟨hu, h2⟩
    exact hc h1
  rcases U₀.eq_empty_or_nonempty with h0 | h0
  · obtain ⟨V, hVU, hV⟩ := hU b
    exact hV.2 fun u hu => hUc' u (hVU hu) (by rw [h0]; exact Set.notMem_empty u)
  obtain ⟨u, hu⟩ := (hUc.mono fun _ h => h.1 : U₀.Countable).exists_eq_range h0
  have hu' : ∀ n, u n ∈ U₀ := fun n => by rw [hu]; exact ⟨n, rfl⟩
  choose a ha1 ha2 ha3 using fun n => exists_seq_of_not_wayBelow hM hUc hU (hu' n).2
  have h1 := weakdist hM hY a ha1
  simp only [ha2, iInf_const] at h1
  refine h1.trans (iSup_le fun f => ?_)
  obtain ⟨V, hVU, hV⟩ := hU (⨅ n, a n (f n))
  refine hV.2 fun w hw => hUc' w (hVU hw) fun hw0 => ?_
  rw [hu] at hw0
  obtain ⟨n, rfl⟩ := hw0
  exact ha3 n (f n) ((hV.1 hw).trans (iInf_le _ n))

end Representation

end FinInv.ContLat
