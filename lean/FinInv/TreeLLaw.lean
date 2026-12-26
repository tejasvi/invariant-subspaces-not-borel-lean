import FinInv.TreeLMap
import FinInv.TreeWait

/-!
# The ancestors of a label

The notation is that of `FinInv/TreeLRun.lean` and `FinInv/GenRun.lean`. This belongs to T. S. Tomar, "Operators with
invariant subspaces do not form a Borel set", Section 5 (ancestors). The proofs are those of `FinInv/TreeLaw.lean` and
`FinInv/TreeWait.lean`, with the birth times `bt t` in place of the numbers `t`.

* `rn n t`: the node at the time `n` that belongs to `t`: the first of the nodes `t`, `par t`, … that is born up to
  the time `n`.
* `lab L S n t h b`: the label `(t, b)` at the time `n`. `exists_lab`: every element of the lattice at the time `n` is
  an element of `L` or a label.
* Let `c` be a copy of the level `m` in the level `m + d`, and let `cm c` be its map. `cm_el`: `cm c` is the identity
  on `L`. For `d ≥ 1`: `cm_bad`: if `t` is not good, then `cm c` maps the labels of `t` to `⊥`. `cm_born`: if `t` is
  good and `rn m t` is born at the time `m`, then `cm c` maps the labels of `t` to `(rn m t, false)`. `sum_cm`: if `t`
  is good and `rn m t` is born before the time `m`, then the image of a label of `t` is uniformly distributed on the
  two labels of `rn m t`. `cm_wait`: if `t` is good and born before the time `m`, then `cm c (t, b)` is `(t, b)` for
  both `b`, or it is `(t, !b)` for both `b`.
* `comp_bad`, `comp_born`, `comp_two`: the compression to `E_m` of the projection of a label of a later level, in
  these three cases.
-/

set_option linter.unusedSectionVars false

namespace FinInv.TreeL

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Gen FinInv.Tree Classical Polynomial

/-! ### The nodes -/

/-- The node at the time `n` that belongs to `t`. -/
noncomputable def rn (n : ℕ) (t : ℕ) : ℕ := if _h : bt t ≤ n then t else rn n (par t)
termination_by t
decreasing_by exact par_lt (Nat.pos_of_ne_zero fun h0 => ‹¬ bt t ≤ n› (by rw [h0, bt_zero]; exact Nat.zero_le n))

theorem ne_zero_of_lt {n t : ℕ} (h : n < bt t) : t ≠ 0 := fun h0 => by
  rw [h0, bt_zero] at h
  exact absurd h (Nat.not_lt_zero n)

theorem rn_of_le {n t : ℕ} (h : bt t ≤ n) : rn n t = t := by
  rw [rn]
  exact dite_eq_left h

theorem rn_of_lt {n t : ℕ} (h : n < bt t) : rn n t = rn n (par t) := by
  rw [rn]
  exact dite_eq_right (not_le.2 h)

theorem bt_rn_le (n t : ℕ) : bt (rn n t) ≤ n := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases le_or_gt (bt t) n with h | h
    · rwa [rn_of_le h]
    · rw [rn_of_lt h]
      exact ih _ (par_lt (Nat.pos_of_ne_zero (ne_zero_of_lt h)))

theorem rn_rn {n m : ℕ} (h : n ≤ m) (t : ℕ) : rn n (rn m t) = rn n t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases le_or_gt (bt t) m with h1 | h1
    · rw [rn_of_le h1]
    · rw [rn_of_lt h1, ih _ (par_lt (Nat.pos_of_ne_zero (ne_zero_of_lt h1))), rn_of_lt (lt_of_le_of_lt h h1)]

theorem good_rn {S : ℕ → Bool} {t : ℕ} (n : ℕ) (h : Good S t) : Good S (rn n t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases le_or_gt (bt t) n with h1 | h1
    · rwa [rn_of_le h1]
    · rw [rn_of_lt h1]
      exact ih _ (par_lt (Nat.pos_of_ne_zero (ne_zero_of_lt h1))) h.par

theorem rn_nd {m n t : ℕ} (hm : m ≤ n) : rn m (nd n t) = rn m t := by
  unfold nd
  split_ifs with h
  · rfl
  · exact (rn_of_lt (by omega)).symm

theorem nd_eq_rn {n t : ℕ} (h : bt t ≤ n + 1) : nd n t = rn n t := by
  rw [← rn_nd (t := t) le_rfl, rn_of_le (nd_le h)]

theorem good_nd {S : ℕ → Bool} {t : ℕ} (n : ℕ) (h : Good S t) : Good S (nd n t) := by
  unfold nd
  split_ifs
  exacts [h, h.par]

/-! ### The labels -/

variable (L : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L] (S : ℕ → Bool)

/-- The label `(t, b)`. -/
noncomputable def lab (n t : ℕ) (h : bt t ≤ n) (b : Bool) : (gl L S).P n := (Un.br (⟨t, h⟩, b) : Un L (Vt n))

/-- An element of `L`. -/
noncomputable def ell (n : ℕ) (a : L) : (gl L S).P n := (Un.el a : Un L (Vt n))

theorem lab_congr {n t t' : ℕ} (h : bt t ≤ n) (h' : bt t' ≤ n) {b b' : Bool} (ht : t = t') (hb : b = b') :
    lab L S n t h b = lab L S n t' h' b' := by
  subst ht hb
  rfl

theorem exists_lab {n : ℕ} (a : (gl L S).P n) : (∃ x, a = ell L S n x) ∨ ∃ t h b, a = lab L S n t h b := by
  rcases (a : Un L (Vt n)) with x | ⟨⟨t, h⟩, b⟩
  exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨t, h, b, rfl⟩]

/-- The swap bits. -/
def bit {n : ℕ} (α : (gl L S).A n) (t : ℕ) (h : bt t ≤ n + 1) : Bool := (show Nd (n + 1) → Bool from α) ⟨t, h⟩

theorem phi_bad {n t : ℕ} (h : bt t ≤ n + 1) (b : Bool) (α : (gl L S).A n) (ht : ¬ Good S t) :
    (gl L S).φ n α (lab L S (n + 1) t h b) = ⊥ := ite_eq_right ht

theorem phi_good {n t : ℕ} (h : bt t ≤ n + 1) (b : Bool) (α : (gl L S).A n) (ht : Good S t) :
    (gl L S).φ n α (lab L S (n + 1) t h b) =
      lab L S n (nd n t) (nd_le h) (if bt (nd n t) = n then false else xor b (bit L S α t h)) := ite_eq_left ht

/-! ### The laws -/

variable (m : ℕ)

/-- The last step of a copy. -/
def ch {d : ℕ} (c : GT.Cp (gl L S) m (d + 1)) : Bool × (gl L S).A (m + d) :=
  (show (Bool × (gl L S).A (m + d)) × _ from c).1

/-- The other steps of a copy. -/
def cs {d : ℕ} (c : GT.Cp (gl L S) m (d + 1)) : GT.Cp (gl L S) m d := (show _ × GT.Cp (gl L S) m d from c).2

theorem cm_succ (d : ℕ) (c : GT.Cp (gl L S) m (d + 1)) (a : (gl L S).P (m + d + 1)) :
    GT.cm (gl L S) m (d + 1) c a = GT.cm (gl L S) m d (cs L S m c) ((gl L S).φ (m + d) (ch L S m c).2 a) := rfl

/-- **The elements of `L`.** -/
theorem cm_el (a : L) (d : ℕ) : ∀ c : GT.Cp (gl L S) m d, GT.cm (gl L S) m d c (ell L S (m + d) a) = ell L S m a := by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih => exact fun c => ih (cs L S m c)

theorem cm_bot (d : ℕ) (c : GT.Cp (gl L S) m d) : GT.cm (gl L S) m d c ⊥ = ⊥ := cm_el L S m ⊥ d c

/-- **Nodes that are not good.** -/
theorem cm_bad (d : ℕ) (c : GT.Cp (gl L S) m (d + 1)) {t : ℕ} (h : bt t ≤ m + d + 1) (b : Bool) (ht : ¬ Good S t) :
    GT.cm (gl L S) m (d + 1) c (lab L S (m + d + 1) t h b) = ⊥ := by
  rw [cm_succ, phi_bad L S h b _ ht]
  exact cm_bot L S m d _

/-- **Nodes that belong to a node that is born at the time `m`.** -/
theorem cm_born (d : ℕ) : ∀ (c : GT.Cp (gl L S) m (d + 1)) {t : ℕ} (h : bt t ≤ m + d + 1) (b : Bool), Good S t →
    bt (rn m t) = m → GT.cm (gl L S) m (d + 1) c (lab L S (m + d + 1) t h b) =
      lab L S m (rn m t) (bt_rn_le m t) false := by
  induction d with
  | zero =>
    intro c t h b ht hm
    refine (congrArg (GT.cm (gl L S) m 0 (cs L S m c)) (phi_good L S (n := m + 0) h b _ ht)).trans ?_
    have h1 : nd m t = rn m t := nd_eq_rn h
    refine lab_congr L S _ _ h1 (ite_eq_left ?_)
    change bt (nd m t) = m
    rw [h1, hm]
  | succ d ih =>
    intro c t h b ht hm
    have h1 : rn m (nd (m + (d + 1)) t) = rn m t := rn_nd (by omega)
    rw [cm_succ, phi_good L S h b _ ht]
    refine (ih (cs L S m c) (nd_le h) _ (good_nd _ ht) ((congrArg bt h1).trans hm)).trans ?_
    exact lab_congr L S _ _ h1 rfl

theorem sum_bit' {n : ℕ} (t : ℕ) (h : bt t ≤ n + 1) (F : Bool → ℂ) (b : Bool) :
    ∑ α : (gl L S).A n, F (xor b (bit L S α t h)) = (Fintype.card ((gl L S).A n) : ℂ) / 2 * (F false + F true) :=
  @FinInv.Tree.sum_bit (Nd (n + 1)) ((gl L S).fA n) ⟨t, h⟩ F b

/-- **Uniform distribution** on the two labels of a node. -/
theorem sum_cm (F : (gl L S).P m → ℂ) (d : ℕ) : ∀ {t : ℕ} (h : bt t ≤ m + d + 1) (b : Bool), Good S t →
    bt (rn m t) < m → ∑ c : GT.Cp (gl L S) m (d + 1), F (GT.cm (gl L S) m (d + 1) c (lab L S (m + d + 1) t h b)) =
      (Fintype.card (GT.Cp (gl L S) m (d + 1)) : ℂ) / 2 *
        (F (lab L S m (rn m t) (bt_rn_le m t) false) + F (lab L S m (rn m t) (bt_rn_le m t) true)) := by
  induction d with
  | zero =>
    intro t h b ht hm
    have hcard := card_cp (gl L S) m 0
    rw [sum_cp, Fintype.sum_prod_type]
    have h1 : nd m t = rn m t := nd_eq_rn h
    have h2 : ∀ (σ : Bool), ∑ α : (gl L S).A (m + 0), ∑ c : GT.Cp (gl L S) m 0,
        F (GT.cm (gl L S) m (0 + 1) ((σ, α), c) (lab L S (m + 0 + 1) t h b)) =
        (Fintype.card ((gl L S).A (m + 0)) : ℂ) / 2 *
          (F (lab L S m (rn m t) (bt_rn_le m t) false) + F (lab L S m (rn m t) (bt_rn_le m t) true)) := fun σ => by
      refine Eq.trans ?_ (sum_bit' L S (n := m + 0) t h (fun x => F (lab L S m (rn m t) (bt_rn_le m t) x)) b)
      refine Finset.sum_congr rfl fun α _ => ?_
      refine (Fintype.sum_unique (fun _ : Unit => F ((gl L S).φ (m + 0) α (lab L S (m + 0 + 1) t h b)))).trans
        (congrArg F ?_)
      refine (phi_good L S (n := m + 0) h b _ ht).trans ?_
      exact lab_congr L S _ _ h1 (ite_eq_right (by change ¬ bt (nd m t) = m; rw [h1]; exact hm.ne))
    rw [Fintype.sum_bool]
    refine (congrArg₂ (· + ·) (h2 true) (h2 false)).trans ?_
    have h3 : (Fintype.card (GT.Cp (gl L S) m (0 + 1)) : ℂ) = 2 * (Fintype.card ((gl L S).A (m + 0)) : ℂ) := by
      have h4 : (Fintype.card (GT.Cp (gl L S) m 0) : ℝ) = 1 := by exact_mod_cast Fintype.card_unit
      rw [h4, mul_one] at hcard
      exact_mod_cast hcard
    rw [h3]
    ring
  | succ d ih =>
    intro t h b ht hm
    have hcard := card_cp (gl L S) m (d + 1)
    rw [sum_cp]
    have h1 : rn m (nd (m + d + 1) t) = rn m t := rn_nd (by omega)
    have h2 : ∀ i : Bool × (gl L S).A (m + (d + 1)), ∑ c : GT.Cp (gl L S) m (d + 1),
        F (GT.cm (gl L S) m (d + 1 + 1) (i, c) (lab L S (m + (d + 1) + 1) t h b)) =
        (Fintype.card (GT.Cp (gl L S) m (d + 1)) : ℂ) / 2 *
          (F (lab L S m (rn m t) (bt_rn_le m t) false) + F (lab L S m (rn m t) (bt_rn_le m t) true)) := fun i => by
      have h3 := ih (nd_le h) (if bt (nd (m + d + 1) t) = m + d + 1 then false else xor b (bit L S i.2 t h))
        (good_nd _ ht) (by rw [h1]; exact hm)
      rw [lab_congr L S (bt_rn_le m _) (bt_rn_le m t) h1 (rfl : false = false),
        lab_congr L S (bt_rn_le m _) (bt_rn_le m t) h1 (rfl : true = true)] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun c _ => congrArg F ?_
      exact congrArg (GT.cm (gl L S) m (d + 1) c) (phi_good L S h b i.2 ht)
    refine (Finset.sum_congr rfl fun i _ => h2 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool]
    have h3 : (Fintype.card (GT.Cp (gl L S) m (d + 1 + 1)) : ℂ) =
        2 * (Fintype.card ((gl L S).A (m + (d + 1))) : ℂ) * (Fintype.card (GT.Cp (gl L S) m (d + 1)) : ℂ) := by
      exact_mod_cast hcard
    rw [h3]
    push_cast
    ring

/-- **A waiting node.** -/
theorem cm_wait {t : ℕ} (hm : bt t < m) (ht : Good S t) (d : ℕ) : ∀ c : GT.Cp (gl L S) m d, ∃ β : Bool, ∀ b,
    GT.cm (gl L S) m d c (lab L S (m + d) t (by omega) b) = lab L S m t hm.le (xor b β) := by
  induction d with
  | zero => exact fun c => ⟨false, fun b => lab_congr L S _ _ rfl (Bool.xor_false b).symm⟩
  | succ d ih =>
    intro c
    obtain ⟨β, hβ⟩ := ih (cs L S m c)
    refine ⟨xor (bit L S (ch L S m c).2 t (by omega)) β, fun b => ?_⟩
    have h1 : nd (m + d) t = t := ite_eq_left (by omega)
    refine (cm_succ L S m d c _).trans ?_
    refine (congrArg (GT.cm (gl L S) m d (cs L S m c)) (phi_good L S (n := m + d) (by omega) b _ ht)).trans ?_
    rw [lab_congr L S _ (show bt t ≤ m + d by omega) h1 (ite_eq_right (by rw [h1]; omega)), hβ]
    exact lab_congr L S _ _ rfl (Bool.xor_assoc _ _ _)

/-! ### Compressions -/

section Comp

variable {L S m} {N t : ℕ} (hN : m < N) (ht : bt t ≤ N) (b : Bool) (x y : ((gl L S).lv m).E)
include hN

theorem comp_bad (h : ¬ Good S t) :
    ‖(inner ℂ (io (el L S) m y) (pp (el L S) N (lab L S N t ht b) (io (el L S) m x)) : ℂ)‖ ≤
      4 * (gl L S).lam m * ‖x‖ * ‖y‖ := by
  obtain ⟨d, rfl⟩ : ∃ d, N = m + d + 1 := ⟨N - m - 1, by omega⟩
  have h1 := mean_near m (el L S) (d + 1) (lab L S (m + d + 1) t ht b) x y
  rw [Finset.sum_eq_zero fun c _ => by rw [cm_bad L S m d c ht b h, sp_bot, inner_zero_right], mul_zero, sub_zero] at h1
  exact h1

theorem comp_born (h : Good S t) (hm : bt (rn m t) = m) :
    ‖(inner ℂ (io (el L S) m y) (pp (el L S) N (lab L S N t ht b) (io (el L S) m x)) : ℂ) -
      inner ℂ y (sp (gl L S) m (sgn m) (lab L S m (rn m t) (bt_rn_le m t) false) x)‖ ≤
        4 * (gl L S).lam m * ‖x‖ * ‖y‖ := by
  obtain ⟨d, rfl⟩ : ∃ d, N = m + d + 1 := ⟨N - m - 1, by omega⟩
  have h1 := mean_near m (el L S) (d + 1) (lab L S (m + d + 1) t ht b) x y
  have hc : ((Fintype.card (GT.Cp (gl L S) m (d + 1)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (card_cp_pos (gl L S) m (d + 1)).ne'
  rw [Finset.sum_congr rfl fun c _ => by rw [cm_born L S m d c ht b h hm], Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Complex.ofReal_natCast, inv_mul_cancel_left₀ hc] at h1
  exact h1

theorem comp_two (h : Good S t) (hm : bt (rn m t) < m) :
    ‖(inner ℂ (io (el L S) m y) (pp (el L S) N (lab L S N t ht b) (io (el L S) m x)) : ℂ) -
      1 / 2 * (inner ℂ y (sp (gl L S) m (sgn m) (lab L S m (rn m t) (bt_rn_le m t) false) x) +
        inner ℂ y (sp (gl L S) m (sgn m) (lab L S m (rn m t) (bt_rn_le m t) true) x))‖ ≤
          4 * (gl L S).lam m * ‖x‖ * ‖y‖ := by
  obtain ⟨d, rfl⟩ : ∃ d, N = m + d + 1 := ⟨N - m - 1, by omega⟩
  have h1 := mean_near m (el L S) (d + 1) (lab L S (m + d + 1) t ht b) x y
  have hc : ((Fintype.card (GT.Cp (gl L S) m (d + 1)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (card_cp_pos (gl L S) m (d + 1)).ne'
  have h2 := sum_cm L S m (fun a => inner ℂ y (sp (gl L S) m (sgn m) a x)) d ht b h hm
  have h3 : ((Fintype.card (GT.Cp (gl L S) m (d + 1)) : ℝ) : ℂ)⁻¹ * ∑ c, inner ℂ y (sp (gl L S) m (sgn m)
      (GT.cm (gl L S) m (d + 1) c (lab L S (m + d + 1) t ht b)) x) =
      1 / 2 * (inner ℂ y (sp (gl L S) m (sgn m) (lab L S m (rn m t) (bt_rn_le m t) false) x) +
        inner ℂ y (sp (gl L S) m (sgn m) (lab L S m (rn m t) (bt_rn_le m t) true) x)) := by
    refine (congrArg _ h2).trans ?_
    rw [← Complex.ofReal_natCast, div_mul_eq_mul_div, mul_div_assoc, inv_mul_cancel_left₀ hc]
    ring
  rw [← h3]
  exact h1

end Comp

end FinInv.TreeL
