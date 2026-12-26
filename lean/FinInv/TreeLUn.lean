import FinInv.SpecTreeL
import FinInv.GenLHgt
import FinInv.SpecCompLatForce

/-!
# The disjoint union of a finite lattice and a set

The notation is that of `FinInv/SpecTreeL.lean`. This belongs to T. S. Tomar, "Operators with invariant subspaces do
not form a Borel set", Section 2.

* `Un.lattice`, `Un.boundedOrder`: the ordered set `Un L V` is a lattice with a least and a greatest element, and `L` is
  a sublattice. `br_inf`, `br_sup`: for `x ∈ V` and any other element `z ≠ ⊥, ⊤` one has `x ∧ z = ⊥` and `x ∨ z = ⊤`.
* `heightLE`: every chain has at most `|L| + 1` elements.
* `tri L V`: the family of sets of pairs that consists of `{(⊤, ⊥)}` and of all sets `{(v_i, v_i) : i = 0, 1, 2}` with
  three different elements `v_i ∈ V`. `forcing_tri`: the hypothesis of part (g) of the step (`FinInv/SpaceFam.lean`) for
  this family. If `i ≠ ⊥` and `c ≠ ⊤`, then `i ≤ v_j` for at most one `j` and `v_j ≤ c` for at most one `j`, so one of
  the three indices is left.
-/

set_option linter.unusedSectionVars false

namespace FinInv.TreeL

open FinInv.CompLat Classical

universe u v

namespace Un

variable {L : Type u} [Lattice L] [BoundedOrder L] [Nontrivial L] {V : Type v}

theorem el_le {a b : L} : (el a : Un L V) ≤ el b ↔ a ≤ b := Iff.rfl

theorem el_le_br {a : L} {x : V} : (el a : Un L V) ≤ br x ↔ a = ⊥ := Iff.rfl

theorem br_le_el {b : L} {x : V} : (br x : Un L V) ≤ el b ↔ b = ⊤ := Iff.rfl

theorem br_le_br {x y : V} : (br x : Un L V) ≤ br y ↔ x = y := Iff.rfl

/-- The supremum. -/
noncomputable def sp : Un L V → Un L V → Un L V
  | el a, el b => el (a ⊔ b)
  | el a, br x => if a = ⊥ then br x else el ⊤
  | br x, el b => if b = ⊥ then br x else el ⊤
  | br x, br y => if x = y then br x else el ⊤

/-- The infimum. -/
noncomputable def nf : Un L V → Un L V → Un L V
  | el a, el b => el (a ⊓ b)
  | el a, br x => if a = ⊤ then br x else el ⊥
  | br x, el b => if b = ⊤ then br x else el ⊥
  | br x, br y => if x = y then br x else el ⊥

theorem le_el_top (z : Un L V) : z ≤ el ⊤ := by
  cases z
  exacts [el_le.2 le_top, br_le_el.2 rfl]

theorem el_bot_le (z : Un L V) : el ⊥ ≤ z := by
  cases z
  exacts [el_le.2 bot_le, el_le_br.2 rfl]

theorem le_sp_left (z z' : Un L V) : z ≤ sp z z' := by
  cases z <;> cases z' <;> dsimp only [sp]
  · exact el_le.2 le_sup_left
  · split_ifs with h
    exacts [el_le_br.2 h, le_el_top _]
  · split_ifs
    exacts [le_rfl, le_el_top _]
  · split_ifs
    exacts [le_rfl, le_el_top _]

theorem le_sp_right (z z' : Un L V) : z' ≤ sp z z' := by
  cases z <;> cases z' <;> dsimp only [sp]
  · exact el_le.2 le_sup_right
  · split_ifs
    exacts [le_rfl, le_el_top _]
  · split_ifs with h
    exacts [el_le_br.2 h, le_el_top _]
  · split_ifs with h
    exacts [br_le_br.2 h.symm, le_el_top _]

theorem sp_le {z z' z'' : Un L V} (h : z ≤ z'') (h' : z' ≤ z'') : sp z z' ≤ z'' := by
  cases z <;> cases z' <;> dsimp only [sp]
  · cases z''
    · exact el_le.2 (sup_le (el_le.1 h) (el_le.1 h'))
    · exact el_le_br.2 (sup_eq_bot_iff.2 ⟨el_le_br.1 h, el_le_br.1 h'⟩)
  · split_ifs with h1
    · exact h'
    · cases z''
      · exact el_le.2 (br_le_el.1 h').ge
      · exact absurd (el_le_br.1 h) h1
  · split_ifs with h1
    · exact h
    · cases z''
      · exact el_le.2 (br_le_el.1 h).ge
      · exact absurd (el_le_br.1 h') h1
  · split_ifs with h1
    · exact h
    · cases z''
      · exact el_le.2 (br_le_el.1 h).ge
      · exact absurd ((br_le_br.1 h).trans (br_le_br.1 h').symm) h1

theorem nf_le_left (z z' : Un L V) : nf z z' ≤ z := by
  cases z <;> cases z' <;> dsimp only [nf]
  · exact el_le.2 inf_le_left
  · split_ifs with h
    exacts [br_le_el.2 h, el_bot_le _]
  · split_ifs
    exacts [le_rfl, el_bot_le _]
  · split_ifs
    exacts [le_rfl, el_bot_le _]

theorem nf_le_right (z z' : Un L V) : nf z z' ≤ z' := by
  cases z <;> cases z' <;> dsimp only [nf]
  · exact el_le.2 inf_le_right
  · split_ifs
    exacts [le_rfl, el_bot_le _]
  · split_ifs with h
    exacts [br_le_el.2 h, el_bot_le _]
  · split_ifs with h
    exacts [br_le_br.2 h, el_bot_le _]

theorem le_nf {z z' z'' : Un L V} (h : z ≤ z') (h' : z ≤ z'') : z ≤ nf z' z'' := by
  cases z' <;> cases z'' <;> dsimp only [nf]
  · cases z
    · exact el_le.2 (le_inf (el_le.1 h) (el_le.1 h'))
    · exact br_le_el.2 (inf_eq_top_iff.2 ⟨br_le_el.1 h, br_le_el.1 h'⟩)
  · split_ifs with h1
    · exact h'
    · cases z
      · exact el_le.2 (el_le_br.1 h').le
      · exact absurd (br_le_el.1 h) h1
  · split_ifs with h1
    · exact h
    · cases z
      · exact el_le.2 (el_le_br.1 h).le
      · exact absurd (br_le_el.1 h') h1
  · split_ifs with h1
    · exact h
    · cases z
      · exact el_le.2 (el_le_br.1 h).le
      · exact absurd ((br_le_br.1 h).symm.trans (br_le_br.1 h')) h1

/-- **The lattice.** -/
noncomputable instance lattice : Lattice (Un L V) :=
  { Un.partialOrder with
    sup := sp
    inf := nf
    le_sup_left := le_sp_left
    le_sup_right := le_sp_right
    sup_le := fun _ _ _ => sp_le
    inf_le_left := nf_le_left
    inf_le_right := nf_le_right
    le_inf := fun _ _ _ => le_nf }

instance boundedOrder : BoundedOrder (Un L V) where
  top := el ⊤
  le_top := le_el_top
  bot := el ⊥
  bot_le := el_bot_le

theorem bot_eq : (⊥ : Un L V) = el ⊥ := rfl

theorem top_eq : (⊤ : Un L V) = el ⊤ := rfl

theorem el_inj {a b : L} (h : (el a : Un L V) = el b) : a = b := Un.el.inj h

theorem br_inj {x y : V} (h : (br x : Un L V) = br y) : x = y := Un.br.inj h

instance nontrivial : Nontrivial (Un L V) := ⟨⟨el ⊥, el ⊤, fun h => bot_ne_top (el_inj h)⟩⟩

theorem br_ne_bot (x : V) : (br x : Un L V) ≠ ⊥ := fun h => nomatch (show (br x : Un L V) = el ⊥ from h)

theorem br_ne_top (x : V) : (br x : Un L V) ≠ ⊤ := fun h => nomatch (show (br x : Un L V) = el ⊤ from h)

theorem le_br {z : Un L V} {x : V} (hz : z ≠ ⊥) (h : z ≤ br x) : z = br x := by
  cases z with
  | el a => exact absurd (congrArg el (el_le_br.1 h)) hz
  | br y => exact congrArg br (br_le_br.1 h)

theorem br_le {z : Un L V} {x : V} (hz : z ≠ ⊤) (h : br x ≤ z) : z = br x := by
  cases z with
  | el a => exact absurd (congrArg el (br_le_el.1 h)) hz
  | br y => exact (congrArg br (br_le_br.1 h)).symm

theorem el_inf (a b : L) : (el a ⊓ el b : Un L V) = el (a ⊓ b) := rfl

theorem el_sup (a b : L) : (el a ⊔ el b : Un L V) = el (a ⊔ b) := rfl

/-- **Infima** with an element of the set. -/
theorem br_inf {x : V} {z : Un L V} (h : z ≠ br x) (ht : z ≠ ⊤) : br x ⊓ z = ⊥ := by
  by_contra hcon
  have h1 := le_br hcon inf_le_left
  exact h (br_le ht (h1.ge.trans inf_le_right))

/-- **Suprema** with an element of the set. -/
theorem br_sup {x : V} {z : Un L V} (h : z ≠ br x) (hb : z ≠ ⊥) : br x ⊔ z = ⊤ := by
  by_contra hcon
  have h1 := br_le hcon le_sup_left
  exact h (le_br hb (le_sup_right.trans h1.le))

/-- The disjoint union as a sum. -/
def equivSum : Un L V ≃ L ⊕ V where
  toFun
    | el a => Sum.inl a
    | br x => Sum.inr x
  invFun
    | Sum.inl a => el a
    | Sum.inr x => br x
  left_inv z := by cases z <;> rfl
  right_inv z := by cases z <;> rfl

noncomputable instance fintype [Fintype L] [Fintype V] : Fintype (Un L V) := Fintype.ofEquiv _ equivSum.symm

/-- **The height.** -/
theorem heightLE [Fintype L] : GenL.HeightLE (Un L V) (Fintype.card L + 1) := by
  intro c hc
  -- the elements of `V` in a chain are equal
  let f : Un L V → Option L := fun z => match z with
    | el a => some a
    | br _ => none
  have hinj : Set.InjOn f (c : Set (Un L V)) := by
    intro z hz z' hz' h
    cases z with
    | el a =>
      cases z' with
      | el b => exact congrArg el (Option.some.inj h)
      | br y => exact absurd h (Option.some_ne_none a)
    | br x =>
      cases z' with
      | el b => exact absurd h.symm (Option.some_ne_none b)
      | br y =>
        by_contra hne
        rcases hc hz hz' hne with h1 | h1
        · exact hne (congrArg br (br_le_br.1 h1))
        · exact hne (congrArg br (br_le_br.1 h1)).symm
  rw [← Finset.card_image_of_injOn hinj, ← Fintype.card_option]
  exact Finset.card_le_univ _

end Un

section Forcing

variable {L : Type} [Lattice L] [BoundedOrder L] [Nontrivial L]

/-- The family of sets of pairs. -/
def tri (L V : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] : Set (Set (Un L V × Un L V)) :=
  {T | T = {(⊤, ⊥)} ∨ ∃ v : Fin 3 → V, Function.Injective v ∧ T = Set.range fun i => (Un.br (v i), Un.br (v i))}

/-- **The hypothesis of part (g)** of the step. -/
theorem forcing_tri {V V' A : Type} (φ : A → Un L V' →o Un L V) (h0 : ∀ α, φ α ⊥ = ⊥) (h1 : ∀ α, φ α ⊤ = ⊤) :
    Forcing φ (fun _ => {i | i ≠ ⊥}) (fun _ => {c | c ≠ ⊤}) (tri L V') where
  nonempty := ⟨_, Or.inl rfl⟩
  row i hi hb := by
    obtain ⟨α, h⟩ := hi
    exact h (by rw [hb]; exact h0 α)
  col c hc ht := by
    obtain ⟨α, h⟩ := hc
    exact h (by rw [ht]; exact h1 α)
  top := top_ne_bot
  bot := bot_ne_top
  mono_row _ := Set.Subset.rfl
  mono_col _ := Set.Subset.rfl
  pair l _ T hT i hi c hc := by
    rcases hT with rfl | ⟨v, hv, rfl⟩
    · exact ⟨_, rfl, fun h => hi (le_bot_iff.1 h), fun h => hc (top_le_iff.1 h), top_ne_bot, bot_ne_top⟩
    · -- an index `j` with `i ≠ v_j` and `c ≠ v_j`
      obtain ⟨j, h2, h3⟩ : ∃ j : Fin 3, i ≠ Un.br (v j) ∧ c ≠ Un.br (v j) := by
        by_contra hcon
        push Not at hcon
        have e1 : ∀ (z : Un L V') (j j' : Fin 3), z = Un.br (v j) → z = Un.br (v j') → j = j' := fun z j j' h h' =>
          hv (Un.br_inj (h.symm.trans h'))
        by_cases k0 : i = Un.br (v 0)
        · exact absurd (e1 c 1 2 (hcon 1 fun h => absurd (e1 i 0 1 k0 h) (by decide))
            (hcon 2 fun h => absurd (e1 i 0 2 k0 h) (by decide))) (by decide)
        · by_cases k1 : i = Un.br (v 1)
          · exact absurd (e1 c 0 2 (hcon 0 k0) (hcon 2 fun h => absurd (e1 i 1 2 k1 h) (by decide))) (by decide)
          · exact absurd (e1 c 0 1 (hcon 0 k0) (hcon 1 k1)) (by decide)
      exact ⟨_, ⟨j, rfl⟩, fun h => h2 (Un.le_br hi h), fun h => h3 (Un.br_le hc h), Un.br_ne_bot _, Un.br_ne_top _⟩

end Forcing

end FinInv.TreeL
