import FinInv.TreeMap
import FinInv.GenRun

/-!
# The ancestors of a label

The notation is that of `FinInv/TreeRun.lean` and `FinInv/GenRun.lean`. This belongs to T. S. Tomar, "Operators with
invariant subspaces do not form a Borel set", Section 5 (ancestors).

* `gt S`: the run for the set `S` as a recursion in the sense of `FinInv/GenRun.lean`.
* `rn n t`: the node at the time `n` that belongs to `t`: the first of the nodes `t`, `par t`, … that is `≤ n`.
* `lab n t b`: the label `(t, b)` at the time `n`.
* Let `c` be a copy of the level `m` in the level `m + d`, `d ≥ 1`, and let `cm c` be its map. `cm_bad`: if `t` is not
  good, then `cm c` maps the labels of `t` to `0`. `cm_born`: if `t` is good and `rn m t = m`, then `cm c` maps the
  labels of `t` to `(m, false)`. `sum_cm`: if `t` is good and `rn m t < m`, then the image of a label of `t` is
  uniformly distributed on the two labels of `rn m t`. `cm_wait`: if `t` is good and `t < m`, then `cm c (t, b)` is
  `(t, b)` for both `b`, or it is `(t, !b)` for both `b`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Tree

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Space FinInv.Gen Classical Polynomial

/-- The run for `S`. -/
noncomputable def gt (S : ℕ → Bool) : GT {0} where
  P n := KX (Vt n)
  A n := Fin (n + 1 + 1) → Bool
  φ := phiO S
  lv n := (sts S n).st.lv
  lam n := (sts S n).st.lam
  V n := ((trun S).sp n).V
  κ n := ((trun S).sp n).κ
  r n := ((trun S).sp n).r
  ν n := ((trun S).sp n).ν
  lam_pos n := (sts S n).st.lam_pos
  pow n := (sts S n).st.pow
  kap n := (sts S n).st.kap
  small n := (sts S n).st.small
  half n := ((trun S).sp n).half
  ortho n := ((trun S).sp n).ortho
  range n := ((trun S).sp n).range
  full n := ((trun S).sp n).full
  mem n := ((trun S).sp n).mem
  near n := ((trun S).sp n).near
  disc := norm_zero_le
  lift n := ((trun S).sp n).lift
  test n := ((trun S).sp n).test
  fam := trun_fam S

/-- The limit space for `S`. -/
noncomputable def eg (S : ℕ → Bool) : Emt (gt S).tw ell2 := emt S

theorem eg_T (S : ℕ → Bool) : (eg S).T = fT S := rfl

/-! ### The nodes -/

/-- The node at the time `n` that belongs to `t`. -/
noncomputable def rn (n : ℕ) (t : ℕ) : ℕ := if _h : t ≤ n then t else rn n (par t)
termination_by t
decreasing_by exact par_lt (by omega)

theorem rn_of_le {n t : ℕ} (h : t ≤ n) : rn n t = t := by
  rw [rn]
  exact dite_eq_left h

theorem rn_of_lt {n t : ℕ} (h : n < t) : rn n t = rn n (par t) := by
  rw [rn]
  exact dite_eq_right (not_le.2 h)

theorem rn_le (n t : ℕ) : rn n t ≤ n := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases le_or_gt t n with h | h
    · rwa [rn_of_le h]
    · rw [rn_of_lt h]
      exact ih _ (par_lt (by omega))

theorem rn_le_self (n t : ℕ) : rn n t ≤ t := by
  rcases le_or_gt t n with h | h
  · rw [rn_of_le h]
  · exact (rn_le n t).trans h.le

theorem rn_rn {n m : ℕ} (h : n ≤ m) (t : ℕ) : rn n (rn m t) = rn n t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases le_or_gt t m with h1 | h1
    · rw [rn_of_le h1]
    · rw [rn_of_lt h1, ih _ (par_lt (by omega)), rn_of_lt (lt_of_le_of_lt h h1)]

theorem good_rn {S : ℕ → Bool} {t : ℕ} (n : ℕ) (h : Good S t) : Good S (rn n t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases le_or_gt t n with h1 | h1
    · rwa [rn_of_le h1]
    · rw [rn_of_lt h1]
      exact ih _ (par_lt (by omega)) h.par

theorem nd_le {n t : ℕ} (h : t ≤ n + 1) : nd n t ≤ n := Nat.le_of_lt_succ (nd_lt n ⟨t, Nat.lt_succ_of_le h⟩)

theorem rn_nd {m n t : ℕ} (hm : m ≤ n) : rn m (nd n t) = rn m t := by
  unfold nd
  split_ifs with h
  · rfl
  · exact (rn_of_lt (by omega)).symm

theorem good_nd {S : ℕ → Bool} {t : ℕ} (n : ℕ) (h : Good S t) : Good S (nd n t) := by
  unfold nd
  split_ifs
  exacts [h, h.par]

/-! ### The labels -/

variable (S : ℕ → Bool)

/-- The label `(t, b)`. -/
def lab (n t : ℕ) (h : t ≤ n) (b : Bool) : (gt S).P n := (kin (⟨t, Nat.lt_succ_of_le h⟩, b) : KX (Vt n))

theorem lab_congr {n t t' : ℕ} (h : t ≤ n) (h' : t' ≤ n) {b b' : Bool} (ht : t = t') (hb : b = b') :
    lab S n t h b = lab S n t' h' b' := by
  subst ht hb
  rfl

theorem exists_lab {n : ℕ} (a : (gt S).P n) : a = ⊥ ∨ a = ⊤ ∨ ∃ t h b, a = lab S n t h b := by
  rcases kx_cases (a : KX (Vt n)) with h | h | ⟨⟨t, b⟩, h⟩
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ⟨t, Nat.le_of_lt_succ t.2, b, h⟩)]

/-- The swap bits. -/
def bit {n : ℕ} (α : (gt S).A n) (t : ℕ) (h : t ≤ n + 1) : Bool :=
  (show Fin (n + 1 + 1) → Bool from α) ⟨t, Nat.lt_succ_of_le h⟩

theorem phi_bad {n t : ℕ} (h : t ≤ n + 1) (b : Bool) (α : (gt S).A n) (ht : ¬ Good S t) :
    (gt S).φ n α (lab S (n + 1) t h b) = ⊥ := ite_eq_right ht

theorem phi_good {n t : ℕ} (h : t ≤ n + 1) (b : Bool) (α : (gt S).A n) (ht : Good S t) :
    (gt S).φ n α (lab S (n + 1) t h b) =
      lab S n (nd n t) (nd_le h) (if nd n t = n then false else xor b (bit S α t h)) := ite_eq_left ht

/-! ### The laws -/

variable (m : ℕ)

/-- The last step of a copy. -/
def ch {d : ℕ} (c : GT.Cp (gt S) m (d + 1)) : Bool × (gt S).A (m + d) := (show (Bool × (gt S).A (m + d)) × _ from c).1

/-- The other steps of a copy. -/
def cs {d : ℕ} (c : GT.Cp (gt S) m (d + 1)) : GT.Cp (gt S) m d := (show _ × GT.Cp (gt S) m d from c).2

theorem cm_succ (d : ℕ) (c : GT.Cp (gt S) m (d + 1)) (a : (gt S).P (m + d + 1)) :
    GT.cm (gt S) m (d + 1) c a = GT.cm (gt S) m d (cs S m c) ((gt S).φ (m + d) (ch S m c).2 a) := rfl

theorem cm_bot (d : ℕ) : ∀ c : GT.Cp (gt S) m d, GT.cm (gt S) m d c ⊥ = ⊥ := by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih => exact fun c => ih (cs S m c)

/-- **Nodes that are not good.** -/
theorem cm_bad (d : ℕ) (c : GT.Cp (gt S) m (d + 1)) {t : ℕ} (h : t ≤ m + d + 1) (b : Bool) (ht : ¬ Good S t) :
    GT.cm (gt S) m (d + 1) c (lab S (m + d + 1) t h b) = ⊥ := by
  rw [cm_succ, phi_bad S h b _ ht]
  exact cm_bot S m d _

/-- **Nodes that belong to the node `m`.** -/
theorem cm_born (d : ℕ) : ∀ (c : GT.Cp (gt S) m (d + 1)) {t : ℕ} (h : t ≤ m + d + 1) (b : Bool), Good S t →
    rn m t = m → GT.cm (gt S) m (d + 1) c (lab S (m + d + 1) t h b) = lab S m m le_rfl false := by
  induction d with
  | zero =>
    intro c t h b ht hm
    refine (congrArg (GT.cm (gt S) m 0 (cs S m c)) (phi_good S (n := m + 0) h b _ ht)).trans ?_
    have h1 : nd m t = m := by
      rw [← rn_nd le_rfl, rn_of_le (nd_le h)] at hm
      exact hm
    exact lab_congr S _ _ h1 (ite_eq_left h1)
  | succ d ih =>
    intro c t h b ht hm
    rw [cm_succ, phi_good S h b _ ht]
    exact ih (cs S m c) (nd_le h) _ (good_nd _ ht) ((rn_nd (by omega)).trans hm)

/-- The sum over the values of one bit. -/
theorem sum_bit {ι : Type} [Fintype (ι → Bool)] (i : ι) (F : Bool → ℂ) (b : Bool) :
    ∑ α : ι → Bool, F (xor b (α i)) = (Fintype.card (ι → Bool) : ℂ) / 2 * (F false + F true) := by
  let f : (ι → Bool) → ι → Bool := fun α => Function.update α i (!α i)
  have hf : Function.Involutive f := fun α => by
    funext j
    by_cases hj : j = i
    · rw [hj]
      simp [f]
    · simp [f, hj]
  have h1 : ∑ α : ι → Bool, F (xor b (α i)) = ∑ α : ι → Bool, F (!xor b (α i)) := by
    rw [← (Equiv.sum_comp hf.toPerm fun α => F (xor b (α i)))]
    refine Finset.sum_congr rfl fun α _ => congrArg F ?_
    change xor b (f α i) = _
    simp [f]
  have h2 : ∀ x : Bool, F x + F (!x) = F false + F true := fun x => by
    cases x
    · rfl
    · exact add_comm _ _
  have h3 : 2 * ∑ α : ι → Bool, F (xor b (α i)) = (Fintype.card (ι → Bool) : ℂ) * (F false + F true) := by
    rw [two_mul]
    nth_rw 2 [h1]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun α _ => h2 _, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  linear_combination h3 / 2

theorem sum_bit' {n : ℕ} (t : ℕ) (h : t ≤ n + 1) (F : Bool → ℂ) (b : Bool) :
    ∑ α : (gt S).A n, F (xor b (bit S α t h)) = (Fintype.card ((gt S).A n) : ℂ) / 2 * (F false + F true) :=
  @sum_bit (Fin (n + 1 + 1)) ((gt S).fA n) ⟨t, Nat.lt_succ_of_le h⟩ F b

/-- **Uniform distribution** on the two labels of a node. -/
theorem sum_cm (F : (gt S).P m → ℂ) (d : ℕ) : ∀ {t : ℕ} (h : t ≤ m + d + 1) (b : Bool), Good S t → rn m t < m →
    ∑ c : GT.Cp (gt S) m (d + 1), F (GT.cm (gt S) m (d + 1) c (lab S (m + d + 1) t h b)) =
      (Fintype.card (GT.Cp (gt S) m (d + 1)) : ℂ) / 2 *
        (F (lab S m (rn m t) (rn_le m t) false) + F (lab S m (rn m t) (rn_le m t) true)) := by
  induction d with
  | zero =>
    intro t h b ht hm
    have hcard := card_cp (gt S) m 0
    rw [sum_cp, Fintype.sum_prod_type]
    have h1 : nd m t = rn m t := by rw [← rn_nd (t := t) le_rfl, rn_of_le (nd_le h)]
    have h2 : ∀ (σ : Bool), ∑ α : (gt S).A (m + 0), ∑ c : GT.Cp (gt S) m 0,
        F (GT.cm (gt S) m (0 + 1) ((σ, α), c) (lab S (m + 0 + 1) t h b)) =
        (Fintype.card ((gt S).A (m + 0)) : ℂ) / 2 *
          (F (lab S m (rn m t) (rn_le m t) false) + F (lab S m (rn m t) (rn_le m t) true)) := fun σ => by
      refine Eq.trans ?_ (sum_bit' S (n := m + 0) t h (fun x => F (lab S m (rn m t) (rn_le m t) x)) b)
      refine Finset.sum_congr rfl fun α _ => ?_
      refine (Fintype.sum_unique (fun _ : Unit => F ((gt S).φ (m + 0) α (lab S (m + 0 + 1) t h b)))).trans
        (congrArg F ?_)
      refine (phi_good S (n := m + 0) h b _ ht).trans ?_
      exact lab_congr S _ _ h1 (ite_eq_right (by change ¬ nd m t = m; rw [h1]; exact hm.ne))
    rw [Fintype.sum_bool]
    refine (congrArg₂ (· + ·) (h2 true) (h2 false)).trans ?_
    have h3 : (Fintype.card (GT.Cp (gt S) m (0 + 1)) : ℂ) = 2 * (Fintype.card ((gt S).A (m + 0)) : ℂ) := by
      have h4 : (Fintype.card (GT.Cp (gt S) m 0) : ℝ) = 1 := by exact_mod_cast Fintype.card_unit
      rw [h4, mul_one] at hcard
      exact_mod_cast hcard
    rw [h3]
    ring
  | succ d ih =>
    intro t h b ht hm
    have hcard := card_cp (gt S) m (d + 1)
    rw [sum_cp]
    have h1 : rn m (nd (m + d + 1) t) = rn m t := rn_nd (by omega)
    have h2 : ∀ i : Bool × (gt S).A (m + (d + 1)), ∑ c : GT.Cp (gt S) m (d + 1),
        F (GT.cm (gt S) m (d + 1 + 1) (i, c) (lab S (m + (d + 1) + 1) t h b)) =
        (Fintype.card (GT.Cp (gt S) m (d + 1)) : ℂ) / 2 *
          (F (lab S m (rn m t) (rn_le m t) false) + F (lab S m (rn m t) (rn_le m t) true)) := fun i => by
      have h3 := ih (nd_le h) (if nd (m + d + 1) t = m + d + 1 then false else xor b (bit S i.2 t h)) (good_nd _ ht)
        (by rw [h1]; exact hm)
      rw [lab_congr S (rn_le m _) (rn_le m t) h1 (rfl : false = false),
        lab_congr S (rn_le m _) (rn_le m t) h1 (rfl : true = true)] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun c _ => congrArg F ?_
      exact congrArg (GT.cm (gt S) m (d + 1) c) (phi_good S h b i.2 ht)
    refine (Finset.sum_congr rfl fun i _ => h2 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool]
    have h3 : (Fintype.card (GT.Cp (gt S) m (d + 1 + 1)) : ℂ) =
        2 * (Fintype.card ((gt S).A (m + (d + 1))) : ℂ) * (Fintype.card (GT.Cp (gt S) m (d + 1)) : ℂ) := by
      exact_mod_cast hcard
    rw [h3]
    push_cast
    ring

/-- **A waiting node.** -/
theorem cm_wait {t : ℕ} (hm : t < m) (ht : Good S t) (d : ℕ) : ∀ c : GT.Cp (gt S) m d, ∃ β : Bool, ∀ b,
    GT.cm (gt S) m d c (lab S (m + d) t (by omega) b) = lab S m t hm.le (xor b β) := by
  induction d with
  | zero => exact fun c => ⟨false, fun b => lab_congr S _ _ rfl (Bool.xor_false b).symm⟩
  | succ d ih =>
    intro c
    obtain ⟨β, hβ⟩ := ih (cs S m c)
    refine ⟨xor (bit S (ch S m c).2 t (by omega)) β, fun b => ?_⟩
    have h1 : nd (m + d) t = t := ite_eq_left (by omega)
    refine (cm_succ S m d c _).trans ?_
    refine (congrArg (GT.cm (gt S) m d (cs S m c)) (phi_good S (n := m + d) (by omega) b _ ht)).trans ?_
    rw [lab_congr S _ (show t ≤ m + d by omega) h1 (ite_eq_right (by rw [h1]; omega)), hβ]
    exact lab_congr S _ _ rfl (Bool.xor_assoc _ _ _)

end FinInv.Tree
