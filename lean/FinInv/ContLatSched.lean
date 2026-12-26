import FinInv.ContLatLimit
import ISP.Base41O

/-!
# The order of the steps

The steps of the tower are arranged in cycles. The cycle `c` consists of
* one splitting step, with the new label `en c`;
* one graph step for every pair `(i, J)` of the index set after the splitting step with `J ≠ ∅` and
  `lab i ≤ sup {lab j : j ∈ J}`;
* one test step;
* one normal step, for the point `ζ c` of `Σ`.

Here `en` is a sequence of nonzero elements of the basis. A state (`St`) consists of a level, the number `λ`, the number
`c` of the cycle, the phase, and a number `κ' ≥ 1` that bounds the sums `kap` of the norms of the projections onto the
blocks of all levels so far. In the graph phase the state contains the list of the pairs that are still to be treated;
it is transported by the map of the index sets of each step.

* `Sched`: a sequence of states whose successive members are connected by steps of the prescribed kind (`Trans`), with
  the errors `β ≤ 2^{-n-2} / κ'` in all steps, `ϱ = 2^{-n} / κ'` in the splitting steps, and `ϱ = 1 / (2 (t + 1)^2)` in
  the graph steps, where `t` is the level at which the next test step begins. `exists_sched`: such a sequence exists.
* `Sched.run`: from the beginning of a graph phase to the test step all pairs of the list are treated. The number `t` is
  known at the beginning of the phase, since the steps of the phase are counted by the list.
* `Sched.exists_cycle`: every cycle occurs. `Sched.exists_near`: the entries of the normal steps come close to every
  point of `Σ` at infinitely many levels, if the points `ζ c` do so; then the spectrum of the limit operator is `Σ`
  (`Emb.spectrum_eq`).

This corresponds to Section 5 of T. S. Tomar, "Continuous lattices of invariant subspaces", version 2, where all pairs
are treated in one step.
-/

set_option linter.unusedSectionVars false

namespace FinInv.ContLat

open Polynomial Filter Topology FinInv.Base0 FinInv.Q81 ISP ISP.Base41

universe u

/-- The phase of a cycle. In the graph phase the list contains the pairs that are still to be treated. -/
inductive Phase (I : Type) where
  | split : Phase I
  | graph : List (I × Finset I) → Phase I
  | normal : Phase I

variable {L : Type u} [CompleteLattice L]

/-- The pairs `(i, J)` that are treated in the graph steps. -/
def CLevel.Pair (𝔏 : CLevel L) (p : 𝔏.I × Finset 𝔏.I) : Prop := p.2.Nonempty ∧ 𝔏.lab p.1 ≤ p.2.sup 𝔏.lab

/-- A state of the construction. -/
structure St (L : Type u) [CompleteLattice L] where
  /-- The level. -/
  lev : CLevel L
  /-- The number `λ`. -/
  lam : ℝ
  /-- The phase. -/
  ph : Phase lev.I
  /-- The number of the cycle. -/
  c : ℕ
  /-- A bound for the numbers `kap` of all levels so far. -/
  kp : ℝ
  lam_pos : 0 < lam
  lam_le : lam ≤ 1
  one_le : 1 ≤ kp
  kap_le : lev.kap ≤ kp
  pairs : ∀ l, ph = Phase.graph l → ∀ p ∈ l, lev.Pair p

/-- The error of the graph steps before a test step at the level `t`. -/
noncomputable def rg (t : ℕ) : ℝ := 1 / (2 * ((t : ℝ) + 1) ^ 2)

theorem rg_pos (t : ℕ) : 0 < rg t := by unfold rg; positivity

/-- The error of the splitting step at the level `n`. -/
noncomputable def rs (n : ℕ) (s : St L) : ℝ := (1 / 2) ^ n / s.kp

/-- A pair, transported by a map of the index sets. -/
def mapPair {I I' : Type} (f : I ↪ I') (p : I × Finset I) : I' × Finset I' := (f p.1, p.2.map f)

open Classical in
/-- The kind of the step from the state `s` to the state `s'`. -/
def Trans (en : ℕ → L) (ζ : ℕ → ℂ) (n : ℕ) (s s' : St L) (K : CLink s.lev s'.lev) : Prop :=
  match s.ph with
  | Phase.split => IsSplit (rs n s) (en s.c) ((Finset.range n).image en) s.lev s'.lev K ∧ s'.c = s.c ∧
      ∃ l, s'.ph = Phase.graph l ∧ ∀ p, s'.lev.Pair p → p ∈ l
  | Phase.graph [] => IsTest n s.lev s'.lev s'.lam K ∧ s'.c = s.c ∧ s'.ph = Phase.normal
  | Phase.graph (p :: l) => IsGraph (rg (n + l.length + 1)) s.lev s'.lev K p.1 p.2 ∧ s'.c = s.c ∧
      s'.ph = Phase.graph (l.map (mapPair K.inc))
  | Phase.normal => IsNormal {ζ s.c} s.lev s'.lev K ∧ s'.c = s.c + 1 ∧ s'.ph = Phase.split

/-- The sequence of the states. -/
structure Sched (Sig : Set ℂ) (en : ℕ → L) (ζ : ℕ → ℂ) where
  /-- The states. -/
  st : ℕ → St L
  /-- The errors of `perp`. -/
  β : ℕ → ℝ
  /-- The links. -/
  K : ∀ n, CLink (st n).lev (st (n + 1)).lev
  step : ∀ n, CStep Sig n (st n).lev (st n).lam (β n) (st (n + 1)).lev (st (n + 1)).lam (K n)
  β_nonneg : ∀ n, 0 ≤ β n
  β_le : ∀ n, β n ≤ (1 / 2) ^ (n + 2) / (st n).kp
  kp_le : ∀ n, (st n).kp ≤ (st (n + 1)).kp
  trans : ∀ n, Trans en ζ n (st n) (st (n + 1)) (K n)
  start : (st 0).ph = Phase.split
  start_c : (st 0).c = 0
  disc : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8

/-- The next state exists. -/
theorem exists_next_state {B : Set L} (hB : IsWayBelowBasis B) {Sig : Set ℂ} (hJ : SmallPoly Sig 0)
    (hSc : IsConnected Sig) (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {en : ℕ → L} (hen : ∀ c, en c ≠ ⊥)
    {ζ : ℕ → ℂ} (hζ : ∀ c, ζ c ∈ Sig) (n : ℕ) (s : St L) :
    ∃ (s' : St L) (β : ℝ) (K : CLink s.lev s'.lev), CStep Sig n s.lev s.lam β s'.lev s'.lam K ∧ 0 ≤ β ∧
      β ≤ (1 / 2) ^ (n + 2) / s.kp ∧ s.kp ≤ s'.kp ∧ Trans en ζ n s s' K := by
  classical
  have hkp : 0 < s.kp := lt_of_lt_of_le one_pos s.one_le
  have hβ : (0 : ℝ) < (1 / 2) ^ (n + 2) / s.kp := by positivity
  -- the next state for a given level
  let mk : ∀ {β : ℝ} {𝔏' : CLevel L} {lam' : ℝ} {K : CLink s.lev 𝔏'} (_ : CStep Sig n s.lev s.lam β 𝔏' lam' K)
      (ph' : Phase 𝔏'.I) (_ : ℕ) (_ : ∀ l, ph' = Phase.graph l → ∀ p ∈ l, 𝔏'.Pair p), St L :=
    fun {β 𝔏' lam' K} h ph' c' hp =>
      { lev := 𝔏', lam := lam', ph := ph', c := c', kp := max s.kp 𝔏'.kap, lam_pos := h.pos
        lam_le := by have h1 := h.half; have h2 := s.lam_le; have h3 := s.lam_pos; linarith
        one_le := s.one_le.trans (le_max_left _ _), kap_le := le_max_right _ _, pairs := hp }
  rcases hph : s.ph with _ | (_ | ⟨p, l⟩) | _
  · obtain ⟨𝔏', lam', K, h1, h2⟩ := exists_split hB hJ h0S hS8 n s.lev s.lam_pos s.lam_le (ϱ := rs n s)
      (by unfold rs; positivity) (hen s.c) ((Finset.range n).image en)
    refine ⟨mk h1 (Phase.graph (Finset.univ.filter fun p => 𝔏'.Pair p).toList) s.c fun l hl p hp => ?_, 0, K, h1,
      le_rfl, hβ.le, le_max_left _ _, ?_⟩
    · cases hl
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 hp)).2
    · unfold Trans
      rw [hph]
      exact ⟨h2, rfl, _, rfl, fun p hp => Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)⟩
  · obtain ⟨𝔏', lam', K, h1, h2⟩ := exists_test hJ hS8 n s.lev s.lam_pos s.lam_le
    refine ⟨mk h1 Phase.normal s.c (fun l hl => by cases hl), 0, K, h1, le_rfl, hβ.le, le_max_left _ _, ?_⟩
    unfold Trans
    rw [hph]
    exact ⟨h2, rfl, rfl⟩
  · have hpp := s.pairs _ hph p List.mem_cons_self
    obtain ⟨𝔏', lam', K, h1, h2⟩ := exists_graph hB hJ h0S hS8 n s.lev s.lam_pos s.lam_le hβ
      (rg_pos (n + l.length + 1)) p.1 p.2 hpp.1 hpp.2
    refine ⟨mk h1 (Phase.graph (l.map (mapPair K.inc))) s.c fun l' hl p' hp' => ?_, _, K, h1, hβ.le, le_rfl,
      le_max_left _ _, ?_⟩
    · cases hl
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp'
      obtain ⟨h3, h4⟩ := s.pairs _ hph q (List.mem_cons_of_mem _ hq)
      refine ⟨h3.map, ?_⟩
      change 𝔏'.lab (K.inc q.1) ≤ (q.2.map K.inc).sup 𝔏'.lab
      rw [Finset.sup_map, h1.lab_inc]
      refine h4.trans (Finset.sup_mono_fun fun j _ => ?_)
      exact (h1.lab_inc j).ge
    · unfold Trans
      rw [hph]
      exact ⟨h2, rfl, rfl⟩
  · obtain ⟨𝔏', lam', K, h1, h2⟩ := exists_normal hJ hSc h0S hS8 (hζ s.c) n s.lev s.lam_pos s.lam_le
    refine ⟨mk h1 Phase.split (s.c + 1) (fun l hl => by cases hl), 0, K, h1, le_rfl, hβ.le, le_max_left _ _, ?_⟩
    unfold Trans
    rw [hph]
    exact ⟨h2, rfl, rfl⟩

/-- A level with one block of dimension at least `5`. -/
theorem exists_start_level : ∃ lv : Lv Unit, 5 ≤ lv.d := by
  have key : ∀ lv : Lv Unit, ∃ lv' : Lv Unit, lv'.d = 2 * lv.d := fun lv => by
    obtain ⟨E', i1, i2, i3, V, S', w', hS, -⟩ := column_step lv.lev () (j₀ := ()) (J₀ := ∅) (Finset.notMem_empty _)
      one_pos one_pos one_pos
    exact ⟨{ E := E', S := S', v := w', d := 2 * lv.d, lev := hS }, rfl⟩
  obtain ⟨l1, h1⟩ := key (lvZero Unit)
  obtain ⟨l2, h2⟩ := key l1
  obtain ⟨l3, h3⟩ := key l2
  have h0 := (lvZero Unit).lev.pos
  exact ⟨l3, by omega⟩

/-- **The sequence of the steps exists.** -/
theorem exists_sched {B : Set L} (hB : IsWayBelowBasis B) {Sig : Set ℂ} (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig)
    (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {en : ℕ → L} (hen : ∀ c, en c ≠ ⊥) {ζ : ℕ → ℂ}
    (hζ : ∀ c, ζ c ∈ Sig) : Nonempty (Sched Sig en ζ) := by
  obtain ⟨lv, hd⟩ := exists_start_level
  let 𝔏₀ : CLevel L :=
    { I := Unit, lv := lv, lab := fun _ => en 0, low := fun _ => ⊥, lab_ne := fun _ => hen 0
      low_lt := fun _ => bot_wayBelow _, dim_ge := by rw [Fintype.card_unit]; exact hd }
  let s₀ : St L :=
    { lev := 𝔏₀, lam := 1, ph := Phase.split, c := 0, kp := max 1 𝔏₀.kap, lam_pos := one_pos, lam_le := le_rfl
      one_le := le_max_left _ _, kap_le := le_max_right _ _, pairs := fun l hl => by cases hl }
  choose nx β K h1 h2 h3 h4 h5 using fun (n : ℕ) (s : St L) => exists_next_state hB hJ hSc h0S hS8 hen hζ n s
  let st : ℕ → St L := fun n => Nat.rec (motive := fun _ => St L) s₀ (fun n s => nx n s) n
  exact ⟨{ st := st
           β := fun n => β n (st n)
           K := fun n => K n (st n)
           step := fun n => h1 n (st n)
           β_nonneg := fun n => h2 n (st n)
           β_le := fun n => h3 n (st n)
           kp_le := fun n => h4 n (st n)
           trans := fun n => h5 n (st n)
           start := rfl
           start_c := rfl
           disc := hS8 }⟩

variable {Sig : Set ℂ} {en : ℕ → L} {ζ : ℕ → ℂ} (𝒮 : Sched Sig en ζ)

/-- The tower of a sequence of states. -/
def Sched.tow : Tow Sig L where
  lev n := (𝒮.st n).lev
  lam n := (𝒮.st n).lam
  β := 𝒮.β
  K := 𝒮.K
  step := 𝒮.step
  β_nonneg := 𝒮.β_nonneg
  lam_zero_pos := (𝒮.st 0).lam_pos
  lam_zero_le := (𝒮.st 0).lam_le
  disc := 𝒮.disc

/-- `J_{n,m} = J_{n+1,m} ∘ J_n`. -/
theorem CTower.JJ_left (𝒯 : CTower Sig L) (n m : ℕ) (h : n + 1 ≤ m) (x : (𝒯.lev n).lv.E) :
    𝒯.JJ n m ((Nat.le_succ n).trans h) x = 𝒯.JJ (n + 1) m h ((𝒯.K n).J x) := by
  induction m, h using Nat.le_induction with
  | base => rw [𝒯.JJ_succ n n le_rfl, 𝒯.JJ_self, 𝒯.JJ_self]
  | succ m h ih => rw [𝒯.JJ_succ n m ((Nat.le_succ n).trans h), 𝒯.JJ_succ (n + 1) m h, ih]

theorem CTower.incl_left (𝒯 : CTower Sig L) (n m : ℕ) (h : n + 1 ≤ m) (i : (𝒯.lev n).I) :
    𝒯.incl n m ((Nat.le_succ n).trans h) i = 𝒯.incl (n + 1) m h ((𝒯.K n).inc i) := by
  induction m, h using Nat.le_induction with
  | base => rw [𝒯.incl_succ n n le_rfl, 𝒯.incl_self, 𝒯.incl_self]
  | succ m h ih => rw [𝒯.incl_succ n m ((Nat.le_succ n).trans h), 𝒯.incl_succ (n + 1) m h, ih]

/-- The relation for the pair `p` between the levels `n` and `m`, with error `ϱ`. -/
def Rel (𝒯 : CTower Sig L) (n m : ℕ) (h : n ≤ m) (ϱ : ℝ) (p : (𝒯.lev n).I × Finset (𝒯.lev n).I) : Prop :=
  ∀ x, (𝒯.lev n).lv.lev.pr p.1 x = x → ∃ g : (𝒯.lev n).I → (𝒯.lev m).lv.E,
    (∀ j ∈ p.2, (𝒯.lev m).lv.lev.pr (𝒯.incl n m h j) (g j) = g j) ∧ ‖𝒯.JJ n m h x - ∑ j ∈ p.2, g j‖ ≤ ϱ * ‖x‖

/-- A relation that is treated in the step from the level `n`. -/
theorem rel_head (𝒯 : CTower Sig L) {n m : ℕ} (h : n + 1 ≤ m) {ϱ : ℝ} {p : (𝒯.lev n).I × Finset (𝒯.lev n).I}
    (hg : ∀ x, (𝒯.lev n).lv.lev.pr p.1 x = x → ∃ g : (𝒯.lev n).I → (𝒯.lev (n + 1)).lv.E,
      (∀ j ∈ p.2, (𝒯.lev (n + 1)).lv.lev.pr ((𝒯.K n).inc j) (g j) = g j) ∧
        ‖(𝒯.K n).J x - ∑ j ∈ p.2, g j‖ ≤ ϱ * ‖x‖) : Rel 𝒯 n m ((Nat.le_succ n).trans h) ϱ p := fun x hx => by
  obtain ⟨g, h1, h2⟩ := hg x hx
  refine ⟨fun j => 𝒯.JJ (n + 1) m h (g j), fun j hj => ?_, ?_⟩
  · rw [𝒯.incl_left n m h]
    exact 𝒯.JJ_block (n + 1) m h (h1 j hj)
  · rw [𝒯.JJ_left n m h, ← map_sum, ← map_sub, (𝒯.JJ (n + 1) m h).norm_map]
    exact h2

/-- A relation that is treated in a later step. -/
theorem rel_tail (𝒯 : CTower Sig L) {n m : ℕ} (h : n + 1 ≤ m) {ϱ : ℝ} {p : (𝒯.lev n).I × Finset (𝒯.lev n).I}
    (hr : Rel 𝒯 (n + 1) m h ϱ (mapPair (𝒯.K n).inc p)) : Rel 𝒯 n m ((Nat.le_succ n).trans h) ϱ p := fun x hx => by
  obtain ⟨g, h1, h2⟩ := hr ((𝒯.K n).J x) ((𝒯.step n).block _ _ hx)
  refine ⟨fun j => g ((𝒯.K n).inc j), fun j hj => ?_, ?_⟩
  · rw [𝒯.incl_left n m h]
    exact h1 ((𝒯.K n).inc j) (Finset.mem_map_of_mem _ hj)
  · have h3 : ∑ j ∈ (mapPair (𝒯.K n).inc p).2, g j = ∑ j ∈ p.2, g ((𝒯.K n).inc j) := Finset.sum_map _ _ _
    rw [(𝒯.K n).J.norm_map, h3] at h2
    rw [𝒯.JJ_left n m h]
    exact h2

/-- **The graph phase.** All pairs of the list are treated until the test step begins. -/
theorem Sched.run (l : ℕ) : ∀ (n m : ℕ) (todo : List ((𝒮.st n).lev.I × Finset (𝒮.st n).lev.I)), todo.length = l →
    (𝒮.st n).ph = Phase.graph todo → ∀ hm : m = n + l, (𝒮.st m).ph = Phase.graph [] ∧ (𝒮.st m).c = (𝒮.st n).c ∧
      Function.Bijective (𝒮.tow.incl n m (by omega)) ∧
      ∀ p ∈ todo, Rel 𝒮.tow.toCTower n m (by omega) (rg m) p := by
  induction l with
  | zero =>
    intro n m todo hl hph hm
    obtain rfl : m = n := by omega
    obtain rfl := List.length_eq_zero_iff.1 hl
    refine ⟨hph, rfl, ?_, fun p hp => absurd hp List.not_mem_nil⟩
    have h1 : 𝒮.tow.incl m m le_rfl = id := funext fun i => 𝒮.tow.incl_self m i
    rw [h1]
    exact Function.bijective_id
  | succ l ih =>
    intro n m todo hl hph hm
    obtain ⟨p, rest, rfl⟩ : ∃ p rest, todo = p :: rest := by
      cases todo with
      | nil => simp at hl
      | cons p rest => exact ⟨p, rest, rfl⟩
    have hr : rest.length = l := by simpa using hl
    have ht := 𝒮.trans n
    unfold Trans at ht
    rw [hph] at ht
    obtain ⟨⟨hb, hg⟩, hc, hph'⟩ := ht
    have hn1 : n + 1 ≤ m := by omega
    obtain ⟨k1, k2, k3, k4⟩ := ih (n + 1) m _ (by rw [List.length_map, hr]) hph' (by omega)
    refine ⟨k1, k2.trans hc, ?_, fun q hq => ?_⟩
    · have h1 : 𝒮.tow.incl n m (by omega) = 𝒮.tow.incl (n + 1) m hn1 ∘ (𝒮.K n).inc :=
        funext fun i => 𝒮.tow.incl_left n m hn1 i
      rw [h1]
      exact k3.comp hb
    · rcases List.mem_cons.1 hq with rfl | hq'
      · have h3 : n + rest.length + 1 = m := by omega
        rw [h3] at hg
        exact rel_head 𝒮.tow.toCTower hn1 hg
      · exact rel_tail 𝒮.tow.toCTower hn1 (k4 _ (List.mem_map.2 ⟨q, hq', rfl⟩))

/-- **One cycle.** After a splitting step at the level `s` there is a test step at a level `t > s` such that all pairs
of the level `s + 1` are treated between `s + 1` and `t`; it is followed by a normal step and by a splitting step. -/
theorem Sched.cycle {s : ℕ} (hs : (𝒮.st s).ph = Phase.split) : ∃ (t : ℕ) (h : s + 1 ≤ t),
    IsTest t (𝒮.st t).lev (𝒮.st (t + 1)).lev (𝒮.st (t + 1)).lam (𝒮.K t) ∧
    Function.Bijective (𝒮.tow.incl (s + 1) t h) ∧
    (∀ p, (𝒮.st (s + 1)).lev.Pair p → Rel 𝒮.tow.toCTower (s + 1) t h (rg t) p) ∧
    IsNormal {ζ (𝒮.st s).c} (𝒮.st (t + 1)).lev (𝒮.st (t + 1 + 1)).lev (𝒮.K (t + 1)) ∧
    (𝒮.st (t + 2)).ph = Phase.split ∧ (𝒮.st (t + 2)).c = (𝒮.st s).c + 1 := by
  have h1 := 𝒮.trans s
  unfold Trans at h1
  rw [hs] at h1
  obtain ⟨-, h2, l, h3, h4⟩ := h1
  obtain ⟨k1, k2, k3, k4⟩ := 𝒮.run l.length (s + 1) (s + 1 + l.length) l rfl h3 rfl
  have h5 := 𝒮.trans (s + 1 + l.length)
  unfold Trans at h5
  rw [k1] at h5
  obtain ⟨h6, h7, h8⟩ := h5
  have h9 := 𝒮.trans (s + 1 + l.length + 1)
  unfold Trans at h9
  rw [h8] at h9
  obtain ⟨h10, h11, h12⟩ := h9
  rw [h7, k2, h2] at h10 h11
  exact ⟨s + 1 + l.length, by omega, h6, k3, fun p hp => k4 p (h4 p hp), h10, h12, h11⟩

/-- Every cycle occurs. -/
theorem Sched.exists_cycle (c : ℕ) : ∃ s, c ≤ s ∧ (𝒮.st s).ph = Phase.split ∧ (𝒮.st s).c = c := by
  induction c with
  | zero => exact ⟨0, le_rfl, 𝒮.start, 𝒮.start_c⟩
  | succ c ih =>
    obtain ⟨s, h1, h2, h3⟩ := ih
    obtain ⟨t, h4, -, -, -, -, h5, h6⟩ := 𝒮.cycle h2
    exact ⟨t + 2, by omega, h5, by rw [h6, h3]⟩

/-- The hypothesis of `Emb.spectrum_eq`. -/
theorem Sched.exists_near (hζ : ∀ z ∈ Sig, ∀ ε > 0, ∀ N, ∃ c ≥ N, ‖ζ c - z‖ < ε) :
    ∀ z ∈ Sig, ∀ ε > 0, ∀ N, ∃ n ≥ N, ∃ k, ‖(𝒮.tow.K n).ν k - z‖ < ε := by
  intro z hz ε hε N
  obtain ⟨c, hc, h1⟩ := hζ z hz ε hε N
  obtain ⟨s, h2, h3, h4⟩ := 𝒮.exists_cycle c
  obtain ⟨t, h5, -, -, -, ⟨-, h6⟩, -, -⟩ := 𝒮.cycle h3
  obtain ⟨k, hk⟩ := h6 _ (Finset.mem_singleton_self _)
  refine ⟨t + 1, by omega, k, ?_⟩
  change ‖(𝒮.K (t + 1)).ν k - z‖ < ε
  rw [hk, h4]
  exact h1

end FinInv.ContLat
