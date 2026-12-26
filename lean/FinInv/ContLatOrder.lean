import FinInv.SpecContLat

/-!
# The way-below relation

Facts about `a ≪ b` in a complete lattice `L` with a basis `B` (`FinInv/SpecContLat.lean`). They are the facts (i) to
(iv) of T. S. Tomar, "Continuous lattices of invariant subspaces", version 2, Section 2; the standard reference for them
is the book of Gierz, Hofmann, Keimel, Lawson, Mislove and Scott on continuous lattices.

* `WayBelow.le`, `WayBelow.mono`, `bot_wayBelow`, `WayBelow.sup`, `finset_sup_wayBelow`: fact (i).
* `exists_between`: `a ≪ b` implies `a ≪ c ≪ b` for some `c ∈ B`, fact (ii).
* `wayBelow_sSup`: fact (iii). `wayBelow_finset_sup`: fact (iv).
* `continuous_of_basis : stmt_continuous_of_basis`.
-/

namespace FinInv.ContLat

universe u

variable {L : Type u} [CompleteLattice L] {a a' b b' : L}

theorem WayBelow.le (h : WayBelow a b) : a ≤ b := by
  obtain ⟨d, hd, h1⟩ := h {b} (Set.singleton_nonempty b) (directedOn_singleton b) (by rw [sSup_singleton])
  rwa [Set.mem_singleton_iff.1 hd] at h1

theorem WayBelow.mono (h : WayBelow a b) (ha : a' ≤ a) (hb : b ≤ b') : WayBelow a' b' := fun D h1 h2 h3 => by
  obtain ⟨d, hd, h4⟩ := h D h1 h2 (hb.trans h3)
  exact ⟨d, hd, ha.trans h4⟩

theorem bot_wayBelow (b : L) : WayBelow ⊥ b := fun _ ⟨d, hd⟩ _ _ => ⟨d, hd, bot_le⟩

theorem WayBelow.sup (h : WayBelow a b) (h' : WayBelow a' b) : WayBelow (a ⊔ a') b := fun D h1 h2 h3 => by
  obtain ⟨d, hd, h4⟩ := h D h1 h2 h3
  obtain ⟨d', hd', h5⟩ := h' D h1 h2 h3
  obtain ⟨c, hc, h6, h7⟩ := h2 d hd d' hd'
  exact ⟨c, hc, sup_le (h4.trans h6) (h5.trans h7)⟩

theorem finset_sup_wayBelow {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, WayBelow (f i) b) :
    WayBelow (s.sup f) b := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact bot_wayBelow b
  | insert i s _ ih =>
    rw [Finset.sup_insert]
    exact (h i (Finset.mem_insert_self i s)).sup (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem directedOn_wayBelow (b : L) : DirectedOn (· ≤ ·) {a | WayBelow a b} := fun x hx y hy =>
  ⟨x ⊔ y, WayBelow.sup hx hy, le_sup_left, le_sup_right⟩

section Basis

variable {B : Set L} (hB : IsWayBelowBasis B)
include hB

theorem isContinuousLattice_of_basis : IsContinuousLattice L := fun b =>
  ⟨fun _ ha => ha.le, fun _ hc => (hB b).2.2.2 fun _ ha => hc ha.2⟩

/-- **Interpolation.** -/
theorem exists_between (h : WayBelow a b) : ∃ c ∈ B, WayBelow a c ∧ WayBelow c b := by
  let D : Set L := {x | ∃ c ∈ B, WayBelow x c ∧ WayBelow c b}
  obtain ⟨c₀, h1, h2⟩ := (hB b).1
  have hD : D.Nonempty := ⟨⊥, c₀, h1, bot_wayBelow _, h2⟩
  have hD' : DirectedOn (· ≤ ·) D := by
    rintro x ⟨c, hc, h3, h4⟩ y ⟨c', hc', h5, h6⟩
    obtain ⟨c'', ⟨h7, h8⟩, h9, h10⟩ := (hB b).2.1 c ⟨hc, h4⟩ c' ⟨hc', h6⟩
    exact ⟨x ⊔ y, ⟨c'', h7, (h3.mono le_rfl h9).sup (h5.mono le_rfl h10), h8⟩, le_sup_left, le_sup_right⟩
  have hD'' : b ≤ sSup D := (hB b).2.2.2 fun c hc => (hB c).2.2.2 fun x hx => le_sSup ⟨c, hc.1, hx.2, hc.2⟩
  obtain ⟨d, ⟨c, hc, h3, h4⟩, h5⟩ := h D hD hD' hD''
  exact ⟨c, hc, h3.mono h5 le_rfl, h4⟩

theorem wayBelow_sSup {D : Set L} (h1 : D.Nonempty) (h2 : DirectedOn (· ≤ ·) D) (h : WayBelow a (sSup D)) :
    ∃ d ∈ D, WayBelow a d := by
  obtain ⟨c, -, h3, h4⟩ := exists_between hB h
  obtain ⟨d, hd, h5⟩ := h4 D h1 h2 le_rfl
  exact ⟨d, hd, h3.mono le_rfl h5⟩

theorem wayBelow_finset_sup {ι : Type*} (s : Finset ι) (f : ι → L) (h : WayBelow a (s.sup f)) :
    ∃ g : ι → L, (∀ i, g i ∈ B ∧ WayBelow (g i) (f i)) ∧ a ≤ s.sup g := by
  let D : Set L := {x | ∃ g : ι → L, (∀ i, g i ∈ B ∧ WayBelow (g i) (f i)) ∧ x = s.sup g}
  choose g₀ hg₀ using fun i => (hB (f i)).1
  have hD : D.Nonempty := ⟨_, g₀, hg₀, rfl⟩
  have hD' : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨g, hg, rfl⟩ _ ⟨g', hg', rfl⟩
    choose k hk1 hk2 hk3 using fun i => (hB (f i)).2.1 (g i) (hg i) (g' i) (hg' i)
    exact ⟨s.sup k, ⟨k, hk1, rfl⟩, Finset.sup_mono_fun fun i _ => hk2 i, Finset.sup_mono_fun fun i _ => hk3 i⟩
  have hD'' : s.sup f ≤ sSup D := by
    classical
    refine Finset.sup_le fun i hi => (hB (f i)).2.2.2 fun x hx => ?_
    have h1 : x ≤ s.sup (Function.update g₀ i x) := by
      have h2 := Finset.le_sup (f := Function.update g₀ i x) hi
      rwa [Function.update_self] at h2
    refine h1.trans (le_sSup ⟨_, fun j => ?_, rfl⟩)
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hx
    · rw [Function.update_of_ne hj]
      exact hg₀ j
  obtain ⟨_, ⟨g, hg, rfl⟩, h5⟩ := h D hD hD' hD''
  exact ⟨g, hg, h5⟩

/-- Below an element `b ≠ ⊥` there is `c ∈ B`, `c ≠ ⊥`, `c ≪ b`, above a given `a ≪ b`. -/
theorem exists_ne_bot_between (hb : b ≠ ⊥) (h : WayBelow a b) : ∃ c ∈ B, c ≠ ⊥ ∧ WayBelow a c ∧ WayBelow c b := by
  obtain ⟨x, hx, hx0⟩ : ∃ x, WayBelow x b ∧ x ≠ ⊥ := by
    by_contra hcon
    push Not at hcon
    exact hb (le_bot_iff.1 ((isContinuousLattice_of_basis hB b).2 fun x hx => (hcon x hx).le))
  obtain ⟨c, hc, h1, h2⟩ := exists_between hB (h.sup hx)
  refine ⟨c, hc, fun h3 => hx0 (le_bot_iff.1 ?_), h1.mono le_sup_left le_rfl, h2⟩
  rw [← h3]
  exact le_sup_right.trans h1.le

end Basis

/-- A lattice with a countable basis is continuous. -/
theorem continuous_of_basis : stmt_continuous_of_basis.{u} := by
  rintro L _ ⟨B, -, hB⟩
  exact ⟨isContinuousLattice_of_basis hB, directedOn_wayBelow⟩

end FinInv.ContLat
