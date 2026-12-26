import FinInv.TreeLTop
import FinInv.GenLComm
import FinInv.CompLatRefl

/-!
# Operators whose invariant subspaces are a finite lattice and the branches of a tree

The statements `stmt_treeL_a`, `stmt_treeL_ab` and `stmt_treeL_paper_ab` of `FinInv/SpecTreeL.lean`, which belong to T.
S. Tomar, "Operators with invariant subspaces do not form a Borel set", section "Trees" (parts (a) and (b) of Theorem
E).

* `partB`: part (b), by `FinInv/GenLComm.lean`. An operator that is a strong limit of polynomials in `T` leaves the
  elements of `Lat T` invariant.
* `Un.congr`: isomorphic lattices `L`, `L'` give isomorphic lattices `L ⊔ X`, `L' ⊔ X`. `exists_small`: every finite
  lattice is isomorphic to a lattice in the lowest universe.
* `treeL_ab`: parts (a) and (b) for all sets of nodes. `treeL_a`: part (a).
* `dec t`: the finite sequence with the number `t`. `treeL_paper_ab`: the theorem for trees. A tree `τ` is replaced by
  the set of the numbers of its elements. This set depends continuously on `τ`, and it has the same infinite branches.
-/

namespace FinInv.TreeL

open ISP FinInv.CompLat Polynomial Filter Topology Classical

universe u v

/-- **Part (b).** -/
theorem partB (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L] (S : ℕ → Bool) : PartB (fL L S) := by
  intro B hB
  have hR : Comm.Cmt (gl L S) :=
    ⟨fun n => (sts L S n).st.okC, fun n => (spT L S n).pe, fun n => (spT L S n).dim⟩
  obtain ⟨q, hq⟩ := Comm.exists_seq (el L S) hR hB
  refine ⟨⟨q, hq⟩, fun M hM x hx => ?_⟩
  exact hM.1.mem_of_tendsto (hq x) (Eventually.of_forall fun n => aeval_mem_of_Lat hM hx (q n))

/-! ### The universe -/

/-- **Isomorphic lattices.** -/
def Un.congr {L : Type u} [Lattice L] [BoundedOrder L] [Nontrivial L] {L' : Type v} [Lattice L'] [BoundedOrder L']
    [Nontrivial L'] (f : L ≃o L') (X : Type) : Un L X ≃o Un L' X where
  toFun
    | Un.el a => Un.el (f a)
    | Un.br x => Un.br x
  invFun
    | Un.el a => Un.el (f.symm a)
    | Un.br x => Un.br x
  left_inv z := by
    cases z
    exacts [congrArg Un.el (f.symm_apply_apply _), rfl]
  right_inv z := by
    cases z
    exacts [congrArg Un.el (f.apply_symm_apply _), rfl]
  map_rel_iff' := by
    intro z z'
    rcases z with a | x <;> rcases z' with b | y
    · exact show f a ≤ f b ↔ a ≤ b from f.le_iff_le
    · exact show f a = ⊥ ↔ a = ⊥ from
        ⟨fun h => f.injective (h.trans f.map_bot.symm), fun h => (congrArg f h).trans f.map_bot⟩
    · exact show f b = ⊤ ↔ b = ⊤ from
        ⟨fun h => f.injective (h.trans f.map_top.symm), fun h => (congrArg f h).trans f.map_top⟩
    · exact show x = y ↔ x = y from Iff.rfl

/-- A copy of a type without any structure. -/
structure Cop (A : Type) where
  /-- The element. -/
  val : A

/-- **The lowest universe.** -/
theorem exists_small (L : Type u) [Lattice L] [BoundedOrder L] [Nontrivial L] [Finite L] :
    ∃ (L' : Type) (_ : Lattice L') (_ : BoundedOrder L') (_ : Nontrivial L') (_ : Finite L'), Nonempty (L ≃o L') := by
  let S : Type := Cop (Shrink.{0} L)
  let f : S ≃ L := ⟨fun a => (equivShrink.{0} L).symm a.val, fun x => ⟨equivShrink.{0} L x⟩,
    fun a => congrArg Cop.mk ((equivShrink.{0} L).apply_symm_apply a.val), (equivShrink.{0} L).symm_apply_apply⟩
  let i1 : Lattice S := {
    le := fun a b => f a ≤ f b
    le_refl := fun a => le_refl (f a)
    le_trans := fun _ _ _ h h' => le_trans (α := L) h h'
    le_antisymm := fun _ _ h h' => f.injective (le_antisymm h h')
    sup := fun a b => f.symm (f a ⊔ f b)
    inf := fun a b => f.symm (f a ⊓ f b)
    le_sup_left := fun a b => by
      rw [f.apply_symm_apply]
      exact le_sup_left
    le_sup_right := fun a b => by
      rw [f.apply_symm_apply]
      exact le_sup_right
    sup_le := fun a b c h h' => by
      rw [f.apply_symm_apply]
      exact sup_le h h'
    inf_le_left := fun a b => by
      rw [f.apply_symm_apply]
      exact inf_le_left
    inf_le_right := fun a b => by
      rw [f.apply_symm_apply]
      exact inf_le_right
    le_inf := fun a b c h h' => by
      rw [f.apply_symm_apply]
      exact le_inf h h' }
  let F : S ≃o L := ⟨f, Iff.rfl⟩
  let i2 : BoundedOrder S := {
    top := f.symm ⊤
    le_top := fun a => by
      change f a ≤ f (f.symm ⊤)
      rw [f.apply_symm_apply]
      exact le_top
    bot := f.symm ⊥
    bot_le := fun a => by
      change f (f.symm ⊥) ≤ f a
      rw [f.apply_symm_apply]
      exact bot_le }
  exact ⟨S, i1, i2, f.nontrivial, Finite.of_equiv L f.symm, ⟨F.symm⟩⟩

/-! ### The theorem -/

theorem PartA.congr {L : Type u} [Lattice L] [BoundedOrder L] [Nontrivial L] {L' : Type v} [Lattice L']
    [BoundedOrder L'] [Nontrivial L'] (f : L ≃o L') {X : Set (ℕ → ℕ)} {T : ell2 →L[ℂ] ell2} {e : Un L' ↥X ≃o ↥(Lat T)}
    (h : PartA T e) : PartA T ((Un.congr f ↥X).trans e) :=
  ⟨h.1, fun _ _ hz => h.2 _ _ ((Un.congr f ↥X).lt_iff_lt.2 hz)⟩

/-- **Parts (a) and (b)** for all sets of nodes. -/
theorem treeL_ab : stmt_treeL_ab.{u} := by
  intro L _ _ _ _
  obtain ⟨L', _, _, _, _, ⟨f⟩⟩ := exists_small L
  have _ : Fintype L' := Fintype.ofFinite L'
  exact ⟨fL L', isQn_fL L', fun S => ⟨partB L' S, (Un.congr f ↥(Brs S)).trans isoZ, (partA S).congr f⟩⟩

/-- **Part (a)** for all sets of nodes. -/
theorem treeL_a : stmt_treeL_a.{u} := by
  intro L _ _ _ _
  obtain ⟨T, hT, h⟩ := treeL_ab L
  exact ⟨T, hT, fun S => (h S).2⟩

/-! ### Trees as sets of finite sequences -/

/-- The finite sequence with the number `t`. -/
def dec (t : ℕ) : List ℕ := if _h : t = 0 then [] else dec (FinInv.Tree.par t) ++ [idx t]
termination_by t
decreasing_by exact FinInv.Tree.par_lt (by omega)

theorem dec_nod (x : ℕ → ℕ) (k : ℕ) : dec (nod x k) = List.ofFn fun i : Fin k => x i := by
  induction k with
  | zero =>
    rw [dec, List.ofFn_zero]
    exact dite_eq_left rfl
  | succ k ih =>
    have h1 : idx (nod x (k + 1)) = x k := idx_pair _ _
    have h2 : nod x (k + 1) ≠ 0 := Nat.succ_ne_zero _
    rw [dec, dite_eq_right h2, par_nod, ih, h1]
    exact (List.concat_eq_append.symm.trans (List.ofFn_succ' fun i : Fin (k + 1) => x i).symm)

/-- The numbers of the elements of a tree. -/
def num (τ : Tr) : ℕ → Bool := fun t => τ.1 (dec t)

theorem continuous_num : Continuous num :=
  continuous_pi fun t => (continuous_apply (dec t)).comp continuous_subtype_val

theorem Brs_num (τ : Tr) : Brs (num τ) = brT τ :=
  Set.ext fun x => forall_congr' fun k => by
    change τ.1 (dec (nod x k)) = true ↔ _
    rw [dec_nod]

/-- **Parts (a) and (b)** for trees, as in the paper. -/
theorem treeL_paper_ab : stmt_treeL_paper_ab.{u} := by
  intro L _ _ _ _
  obtain ⟨T, hT, h⟩ := treeL_ab L
  refine ⟨fun τ => T (num τ), ⟨hT.1.comp continuous_num, fun τ => hT.2 _⟩, fun τ => ⟨(h (num τ)).1, ?_⟩⟩
  have h1 := (h (num τ)).2
  rwa [Brs_num] at h1

end FinInv.TreeL
