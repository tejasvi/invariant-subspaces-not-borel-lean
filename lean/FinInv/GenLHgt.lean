import Mathlib

/-!
# Least and greatest elements in lattices with a bound for the chains

* `HeightLE L h`: every chain in the ordered set `L` has at most `h` elements.
* `rk h x`: the largest number `≤ h` of elements of a chain whose elements are all `< x`. `rk_lt`: if every chain has
  at most `h` elements, then this number is strictly increasing in `x`. `heightLE_dual`: the bound holds for the
  reversed order as well.
* `exists_least`, `exists_greatest`: so in a lattice with such a bound every nonempty set that is closed under infima
  has a least element, and every nonempty set that is closed under suprema has a greatest element. The set can be
  infinite.
-/

namespace FinInv.GenL

open Classical

universe u

/-- Every chain has at most `h` elements. -/
def HeightLE (L : Type u) [PartialOrder L] (h : ℕ) : Prop := ∀ c : Finset L, IsChain (· ≤ ·) (c : Set L) → c.card ≤ h

section Rank

variable {M : Type u} [PartialOrder M]

/-- The largest number `≤ h` of elements of a chain whose elements are all `< x`. -/
noncomputable def rk (h : ℕ) (x : M) : ℕ :=
  Nat.findGreatest (fun k => ∃ c : Finset M, IsChain (· ≤ ·) (c : Set M) ∧ (∀ y ∈ c, y < x) ∧ c.card = k) h

theorem rk_lt {h : ℕ} (hM : HeightLE M h) {x y : M} (hxy : x < y) : rk h x < rk h y := by
  have h0 : ∃ c : Finset M, IsChain (· ≤ ·) (c : Set M) ∧ (∀ y ∈ c, y < x) ∧ c.card = 0 :=
    ⟨∅, by simp, fun _ hy => absurd hy (Finset.notMem_empty _), rfl⟩
  obtain ⟨c, h1, h2, h3⟩ := Nat.findGreatest_spec (P := fun k => ∃ c : Finset M, IsChain (· ≤ ·) (c : Set M) ∧
    (∀ y ∈ c, y < x) ∧ c.card = k) (Nat.zero_le h) h0
  have h4 : IsChain (· ≤ ·) ((insert x c : Finset M) : Set M) := by
    rw [Finset.coe_insert]
    exact h1.insert fun y hy _ => Or.inr (h2 y hy).le
  have h5 : (insert x c).card = c.card + 1 := Finset.card_insert_of_notMem fun h => lt_irrefl _ (h2 x h)
  have h6 := hM _ h4
  refine lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_findGreatest (by rw [h5, h3] at h6; exact h6)
    ⟨insert x c, h4, fun z hz => ?_, by rw [h5, h3]; rfl⟩)
  rcases Finset.mem_insert.1 hz with rfl | hz
  exacts [hxy, (h2 z hz).trans hxy]

theorem heightLE_dual {h : ℕ} (hM : HeightLE M h) : HeightLE Mᵒᵈ h := fun c hc =>
  hM (show Finset M from c) fun _ hx _ hy hxy => (hc hx hy hxy).symm

end Rank

variable {L : Type u} [Lattice L]

/-- **Least elements.** -/
theorem exists_least {h : ℕ} (hL : HeightLE L h) {A : Set L} (hne : A.Nonempty) (hA : ∀ a ∈ A, ∀ b ∈ A, a ⊓ b ∈ A) :
    ∃ a ∈ A, ∀ b ∈ A, a ≤ b := by
  obtain ⟨a, ha, hmin⟩ := WellFounded.has_min (InvImage.wf (rk h) Nat.lt_wfRel.wf) A hne
  refine ⟨a, ha, fun b hb => ?_⟩
  by_contra hab
  exact hmin _ (hA a ha b hb) (rk_lt hL (lt_of_le_of_ne inf_le_left fun h1 => hab (inf_eq_left.1 h1)))

/-- **Greatest elements.** -/
theorem exists_greatest {h : ℕ} (hL : HeightLE L h) {A : Set L} (hne : A.Nonempty)
    (hA : ∀ a ∈ A, ∀ b ∈ A, a ⊔ b ∈ A) : ∃ a ∈ A, ∀ b ∈ A, b ≤ a := by
  obtain ⟨a, ha, hmin⟩ := WellFounded.has_min
    (InvImage.wf (fun x : L => rk h (OrderDual.toDual x)) Nat.lt_wfRel.wf) A hne
  refine ⟨a, ha, fun b hb => ?_⟩
  by_contra hab
  have h1 : a < a ⊔ b := lt_of_le_of_ne le_sup_left fun h1 => hab (sup_eq_left.1 h1.symm)
  exact hmin _ (hA a ha b hb) (rk_lt (heightLE_dual hL) (OrderDual.toDual_lt_toDual.2 h1))

end FinInv.GenL
