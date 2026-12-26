import FinInv.SpecCompLat
import Mathlib.Topology.UrysohnsLemma

/-!
# Compact ordered lattices: continuous increasing functions

* `exists_between_sets`: if every element of `A` is below every element of `B`, there is an element between `A` and
  `B`.
* `IsCompactOrderedLattice.lattice`, `IsCompactOrderedLattice.boundedOrder`: the lattice operations and the least and
  the greatest element of a compact ordered lattice.
* `exists_monotone`: for `a ≰ b` there is a continuous increasing function `f : X → ℝ` with `f x = 1` for `x ≥ a` and
  `f x = 0` for `x ≤ b`. This follows from two results of Nachbin. Mathlib's construction for Urysohn's lemma uses
  pairs of a closed set `C` and an open set `U ⊇ C` and allows a condition on these pairs. Here the condition is that
  `U` is an upper set. If `C ⊆ U` is closed and `U` is an open upper set, there is an open set `W` that contains all
  elements above elements of `C` and whose closure is contained in `U`; the set of the `x` such that all `y ≥ x` are
  in `W` is open, because the set of the elements below elements of a closed set is closed.
* `functions : stmt_functions`: countably many of these functions are sufficient, since `X × X` is second countable.
-/

namespace FinInv.CompLat

open Set Topology TopologicalSpace

universe u

variable {X : Type u} [TopologicalSpace X]

section Compact

variable [PartialOrder X] [CompactSpace X] [OrderClosedTopology X]

theorem isClosed_above {C : Set X} (hC : IsClosed C) : IsClosed {y | ∃ x ∈ C, x ≤ y} := by
  have h1 : IsClosed {p : X × X | p.1 ∈ C ∧ p.1 ≤ p.2} :=
    (hC.preimage continuous_fst).inter OrderClosedTopology.isClosed_le'
  have h2 := isClosedMap_snd_of_compactSpace _ h1
  have h3 : {y | ∃ x ∈ C, x ≤ y} = Prod.snd '' {p : X × X | p.1 ∈ C ∧ p.1 ≤ p.2} := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨(x, y), ⟨hx, hxy⟩, rfl⟩, fun ⟨p, ⟨hp, hpy⟩, h⟩ => ⟨p.1, hp, h ▸ hpy⟩⟩
  rwa [h3]

theorem isClosed_below {C : Set X} (hC : IsClosed C) : IsClosed {x | ∃ y ∈ C, x ≤ y} := by
  have h1 : IsClosed {p : X × X | p.2 ∈ C ∧ p.1 ≤ p.2} :=
    (hC.preimage continuous_snd).inter OrderClosedTopology.isClosed_le'
  have h2 := isClosedMap_fst_of_compactSpace _ h1
  have h3 : {x | ∃ y ∈ C, x ≤ y} = Prod.fst '' {p : X × X | p.2 ∈ C ∧ p.1 ≤ p.2} := by
    ext x
    exact ⟨fun ⟨y, hy, hxy⟩ => ⟨(x, y), ⟨hy, hxy⟩, rfl⟩, fun ⟨p, ⟨hp, hpy⟩, h⟩ => ⟨p.2, hp, h ▸ hpy⟩⟩
  rwa [h3]

/-- The step in the construction of increasing functions. -/
theorem exists_upper_between {c w : Set X} (hc : IsClosed c) (hwu : IsUpperSet w) (hw : IsOpen w) (hcw : c ⊆ w) :
    ∃ v : Set X, IsOpen v ∧ c ⊆ v ∧ closure v ⊆ w ∧ IsUpperSet v ∧ IsUpperSet w := by
  have h1 : {y | ∃ x ∈ c, x ≤ y} ⊆ w := fun y ⟨x, hx, hxy⟩ => hwu hxy (hcw hx)
  obtain ⟨v, hv, h2, h3⟩ := normal_exists_closure_subset (isClosed_above hc) hw h1
  refine ⟨{x | ∃ y ∈ vᶜ, x ≤ y}ᶜ, (isClosed_below hv.isClosed_compl).isOpen_compl, fun x hx => ?_, ?_, ?_, hwu⟩
  · rintro ⟨y, hy, hxy⟩
    exact hy (h2 ⟨x, hx, hxy⟩)
  · refine (closure_mono fun x hx => ?_).trans h3
    by_contra hxv
    exact hx ⟨x, hxv, le_rfl⟩
  · intro x y hxy hx ⟨z, hz, hyz⟩
    exact hx ⟨z, hz, hxy.trans hyz⟩

omit [CompactSpace X] [OrderClosedTopology X] in
theorem approx_antitone (n : ℕ) : ∀ c : Urysohns.CU fun _ U : Set X => IsUpperSet U, Antitone (c.approx n) := by
  induction n with
  | zero =>
    intro c x y hxy
    change indicator c.Uᶜ 1 y ≤ indicator c.Uᶜ (1 : X → ℝ) x
    by_cases hx : x ∈ c.U
    · rw [indicator_of_notMem (show y ∉ c.Uᶜ from fun h => h (c.P_C_U hxy hx))]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
    · rw [indicator_of_mem (show x ∈ c.Uᶜ from hx)]
      exact indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le_one
  | succ n ih => exact fun c x y hxy => midpoint_le_midpoint (ih c.left hxy) (ih c.right hxy)

/-- **Increasing functions.** -/
theorem exists_monotone {a b : X} (hab : ¬ a ≤ b) :
    ∃ f : X → ℝ, Continuous f ∧ Monotone f ∧ (∀ x, a ≤ x → f x = 1) ∧ ∀ x, x ≤ b → f x = 0 := by
  let c : Urysohns.CU fun _ U : Set X => IsUpperSet U :=
    { C := Ici a
      U := (Iic b)ᶜ
      P_C_U := fun x y hxy hx hy => hx (hxy.trans hy)
      closed_C := isClosed_Ici
      open_U := isClosed_Iic.isOpen_compl
      subset := fun x hx hxb => hab (le_trans hx hxb)
      hP := fun h1 h2 h3 h4 => exists_upper_between h1 h2 h3 h4 }
  refine ⟨fun x => 1 - c.lim x, continuous_const.sub c.continuous_lim, fun x y hxy => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · refine sub_le_sub_left (ciSup_mono (c.bddAbove_range_approx x) fun n => approx_antitone n c hxy) 1
  · change 1 - c.lim x = 1
    rw [c.lim_of_mem_C x hx, sub_zero]
  · change 1 - c.lim x = 0
    rw [c.lim_of_notMem_U x fun h => h hx, sub_self]

end Compact

/-- An element between two sets. -/
theorem exists_between_sets [Lattice X] [BoundedOrder X] [CompactSpace X] [OrderClosedTopology X] {A B : Set X}
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) : ∃ c, (∀ a ∈ A, a ≤ c) ∧ ∀ b ∈ B, c ≤ b := by
  classical
  let t : Finset A × Finset B → Set X := fun s => {x | (∀ a ∈ s.1, (a : X) ≤ x) ∧ ∀ b ∈ s.2, x ≤ (b : X)}
  have ht : ∀ s, IsClosed (t s) := fun s => by
    have h1 : t s = (⋂ a ∈ s.1, Ici (a : X)) ∩ ⋂ b ∈ s.2, Iic (b : X) := by
      ext x
      simp only [t, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Ici, mem_Iic]
    rw [h1]
    exact (isClosed_biInter fun _ _ => isClosed_Ici).inter (isClosed_biInter fun _ _ => isClosed_Iic)
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t (fun s s' =>
      ⟨(s.1 ∪ s'.1, s.2 ∪ s'.2), fun x hx => ⟨fun a ha => hx.1 a (Finset.mem_union_left _ ha), fun b hb =>
        hx.2 b (Finset.mem_union_left _ hb)⟩, fun x hx => ⟨fun a ha => hx.1 a (Finset.mem_union_right _ ha),
          fun b hb => hx.2 b (Finset.mem_union_right _ hb)⟩⟩)
    (fun s => ⟨s.1.sup fun a => (a : X), fun a ha => Finset.le_sup (f := fun a : A => (a : X)) ha, fun b _ =>
      Finset.sup_le fun a _ => h a a.2 b b.2⟩) (fun s => (ht s).isCompact) ht
  rw [mem_iInter] at hc
  exact ⟨c, fun a ha => (hc ({⟨a, ha⟩}, ∅)).1 _ (Finset.mem_singleton_self _),
    fun b hb => (hc (∅, {⟨b, hb⟩})).2 _ (Finset.mem_singleton_self _)⟩

section Structure

variable [PartialOrder X] (h : IsCompactOrderedLattice X)
include h

/-- The lattice operations of a compact ordered lattice. -/
@[instance_reducible]
noncomputable def IsCompactOrderedLattice.lattice : Lattice X where
  sup a b := (h.sup a b).choose
  inf a b := (h.inf a b).choose
  le_sup_left a b := (h.sup a b).choose_spec.1 (mem_insert a _)
  le_sup_right a b := (h.sup a b).choose_spec.1 (mem_insert_of_mem a rfl)
  sup_le a b c hac hbc := (h.sup a b).choose_spec.2 (by rintro x (rfl | rfl); exacts [hac, hbc])
  inf_le_left a b := (h.inf a b).choose_spec.1 (mem_insert a _)
  inf_le_right a b := (h.inf a b).choose_spec.1 (mem_insert_of_mem a rfl)
  le_inf a b c hab hac := (h.inf b c).choose_spec.2 (by rintro x (rfl | rfl); exacts [hab, hac])

theorem IsCompactOrderedLattice.orderClosed : OrderClosedTopology X := ⟨h.closed⟩

theorem IsCompactOrderedLattice.exists_bot [Nonempty X] : ∃ b : X, ∀ x, b ≤ x := by
  have _ := h.compact
  have _ := h.orderClosed
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun x : X => Iic x)
    (fun a b => by
      obtain ⟨c, hc⟩ := h.inf a b
      exact ⟨c, Iic_subset_Iic.2 (hc.1 (mem_insert a _)), Iic_subset_Iic.2 (hc.1 (mem_insert_of_mem a rfl))⟩)
    (fun x => ⟨x, le_rfl⟩) (fun x => isClosed_Iic.isCompact) fun x => isClosed_Iic
  exact ⟨b, fun x => mem_iInter.1 hb x⟩

theorem IsCompactOrderedLattice.exists_top [Nonempty X] : ∃ b : X, ∀ x, x ≤ b := by
  have _ := h.compact
  have _ := h.orderClosed
  obtain ⟨b, hb⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun x : X => Ici x)
    (fun a b => by
      obtain ⟨c, hc⟩ := h.sup a b
      exact ⟨c, Ici_subset_Ici.2 (hc.1 (mem_insert a _)), Ici_subset_Ici.2 (hc.1 (mem_insert_of_mem a rfl))⟩)
    (fun x => ⟨x, le_rfl⟩) (fun x => isClosed_Ici.isCompact) fun x => isClosed_Ici
  exact ⟨b, fun x => mem_iInter.1 hb x⟩

/-- The least and the greatest element of a compact ordered lattice. -/
@[instance_reducible]
noncomputable def IsCompactOrderedLattice.boundedOrder [Nonempty X] : BoundedOrder X where
  bot := h.exists_bot.choose
  bot_le := h.exists_bot.choose_spec
  top := h.exists_top.choose
  le_top := h.exists_top.choose_spec

end Structure

/-- **Functions that determine the order.** -/
theorem functions : stmt_functions.{u} := by
  intro X _ _ _ _ h
  have _ := h.compact
  have _ := h.metrizable
  have _ := h.orderClosed
  let _ := metrizableSpaceMetric X
  have _ : SecondCountableTopology X := inferInstance
  choose f hf1 hf2 hf3 hf4 using fun p : {p : X × X // ¬ p.1 ≤ p.2} => exists_monotone p.2
  obtain ⟨T, hTc, hT⟩ := isOpen_iUnion_countable (fun p => {q : X × X | f p q.2 < f p q.1}) fun p =>
    isOpen_lt ((hf1 p).comp continuous_snd) ((hf1 p).comp continuous_fst)
  have h1 : ∀ a b : X, ¬ a ≤ b → ∃ p ∈ T, f p b < f p a := fun a b hab => by
    have h2 : (a, b) ∈ ⋃ p, {q : X × X | f p q.2 < f p q.1} := mem_iUnion.2 ⟨⟨(a, b), hab⟩, by
      change f _ b < f _ a
      rw [hf3 ⟨(a, b), hab⟩ a le_rfl, hf4 ⟨(a, b), hab⟩ b le_rfl]
      exact one_pos⟩
    rw [← hT] at h2
    obtain ⟨p, hp, h3⟩ := mem_iUnion₂.1 h2
    exact ⟨p, hp, h3⟩
  obtain ⟨p₀, hp₀, -⟩ := h1 ⊤ ⊥ fun h => bot_ne_top (le_antisymm bot_le h)
  obtain ⟨g, rfl⟩ := hTc.exists_eq_range ⟨p₀, hp₀⟩
  refine ⟨fun i => f (g i), fun i => hf1 _, fun i => hf2 _, fun i => hf4 _ _ bot_le, fun i => hf3 _ _ le_top,
    fun a b hab => ?_⟩
  by_contra hcon
  obtain ⟨_, ⟨i, rfl⟩, h2⟩ := h1 a b hcon
  exact not_le_of_gt h2 (hab i)

end FinInv.CompLat
