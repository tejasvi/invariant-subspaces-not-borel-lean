import FinInv.SpecSpaceOp
import FinInv.SpaceGrid
import Mathlib.Data.Fintype.BigOperators

/-!
# Random maps with given laws

Let `b_z`, `z ∈ L'`, be probability measures on `L` with rational values, where `L = KX V` and `L' = KX V'` are the
lattices of `FinInv/SpecSpaceOp.lean`. This file constructs a finite set `A` and maps `φ_α : L' → L`, `α ∈ A`, such
that for uniformly distributed `α` the value `φ_α(z)` has the law `b_z`, and the values at two different points are
independent.

* `exists_common`: with a common denominator `R` of all values there are maps `h_z : Fin R → L` such that `h_z(i)`,
  `i` uniformly distributed, has the law `b_z`.
* `Maps b`: the set `A = (L' → Fin R)` and `φ_α(z) = h_z(α(z))`. `law1` and `law2` are the statements on the laws.
  `mean1` and `mean2` are the corresponding means of functions of `φ_α(z)` and of `(φ_α(z), φ_α(z'))`.
* The lattice structure of `KX V`. If `b_0 = δ_0` and `b_1 = δ_1`, then the maps `φ_α` preserve `0` and `1`, and hence
  they are increasing (`Maps.hom`).
-/

namespace FinInv.Space

open FinInv.CompLat Classical Finset

/-! ### The lattices -/

section Lattice

variable {V : Type}

noncomputable instance instLatticeKX : Lattice (KX V) where
  sup a b := if a ≤ b then b else if b ≤ a then a else ktop
  inf a b := if a ≤ b then a else if b ≤ a then b else kbot
  le_sup_left a b := by
    split_ifs with h1 h2
    exacts [h1, le_rfl, le_ktop a]
  le_sup_right a b := by
    split_ifs with h1 h2
    exacts [le_rfl, h2, le_ktop b]
  sup_le a b c h h' := by
    split_ifs with h1 h2
    · exact h'
    · exact h
    · rcases h with h | h | h
      · exact absurd (h ▸ h') h2
      · exact absurd (h ▸ kbot_le b) h1
      · exact h ▸ le_rfl
  inf_le_left a b := by
    split_ifs with h1 h2
    exacts [le_rfl, h2, kbot_le a]
  inf_le_right a b := by
    split_ifs with h1 h2
    exacts [h1, le_rfl, kbot_le b]
  le_inf a b c h h' := by
    split_ifs with h1 h2
    · exact h
    · exact h'
    · rcases h with h | h | h
      · exact absurd (h ▸ h') h1
      · exact h ▸ le_rfl
      · exact absurd (h ▸ le_ktop c) h2

instance instBoundedOrderKX : BoundedOrder (KX V) where
  bot := kbot
  top := ktop
  bot_le := kbot_le
  le_top := le_ktop

end Lattice

/-! ### The laws -/

/-- Maps with the laws `b_z`. -/
theorem exists_common {S S' : Type} [Fintype S] [Fintype S'] {b : S' → S → ℝ} (hb : ∀ z, IsProb univ (b z))
    (hr : ∀ z, IsRat (b z)) : ∃ (R : ℕ) (h : S' → Fin R → S), 0 < R ∧
      ∀ z v, ∑ i, (if h z i = v then (1 : ℝ) else 0) = R * b z v := by
  choose q hq using hr
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ∏ z, ∏ v, (q z v).den := ⟨_, rfl⟩
  have hR0 : 0 < R := hR ▸ prod_pos fun z _ => prod_pos fun v _ => (q z v).den_pos
  have h1 : ∀ z v, ∃ c : ℕ, (c : ℝ) = R * b z v := fun z v => by
    obtain ⟨t, ht⟩ : (q z v).den ∣ R := hR ▸
      (dvd_prod_of_mem (fun v => (q z v).den) (mem_univ v)).trans
        (dvd_prod_of_mem (fun z => ∏ v, (q z v).den) (mem_univ z))
    have h2 : 0 ≤ q z v := by
      have h3 := (hb z).nonneg v
      rw [hq] at h3
      exact_mod_cast h3
    have h4 : 0 ≤ (q z v).num := Rat.num_nonneg.2 h2
    refine ⟨t * (q z v).num.toNat, ?_⟩
    have h5 : (((q z v).num.toNat : ℕ) : ℚ) = (q z v).num := by exact_mod_cast Int.toNat_of_nonneg h4
    have h6 : ((t * (q z v).num.toNat : ℕ) : ℚ) = (R : ℚ) * q z v := by
      have h7 : (q z v).den * q z v = (q z v).num := by
        rw [mul_comm]
        exact Rat.mul_den_eq_num (q z v)
      rw [ht]
      push_cast
      rw [h5, ← h7]
      ring
    rw [hq]
    exact_mod_cast h6
  choose c hc using h1
  have h2 : ∀ z, ∑ v, c z v = R := fun z => by
    have h3 : ((∑ v, c z v : ℕ) : ℝ) = R := by
      push_cast
      rw [sum_congr rfl fun v _ => hc z v, ← mul_sum, (hb z).sum, mul_one]
    exact_mod_cast h3
  have e : ∀ z, Nonempty ((Σ v, Fin (c z v)) ≃ Fin R) := fun z => by
    refine Fintype.card_eq.1 ?_
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    exact h2 z
  let e := fun z => (e z).some
  refine ⟨R, fun z i => ((e z).symm i).1, hR0, fun z v => ?_⟩
  rw [(e z).symm.sum_comp fun x : Σ v, Fin (c z v) => if x.1 = v then (1 : ℝ) else 0, Fintype.sum_sigma,
    sum_eq_single v (fun u _ hu => sum_eq_zero fun _ _ => ite_eq_right hu) fun h => absurd (mem_univ v) h]
  simp only [ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact hc z v

/-- Random maps with the laws `b_z`. -/
structure Maps {V V' : Type} [Fintype V] [Fintype V'] (b : KX V' → KX V → ℝ) where
  /-- The index set. -/
  A : Type
  [fA : Fintype A]
  [nA : Nonempty A]
  /-- The maps. -/
  φ : A → KX V' → KX V
  law1 : ∀ z v, (Fintype.card A : ℝ)⁻¹ * ∑ α, (if φ α z = v then (1 : ℝ) else 0) = b z v
  law2 : ∀ z z', z ≠ z' → ∀ v v', (Fintype.card A : ℝ)⁻¹ * ∑ α, ((if φ α z = v then (1 : ℝ) else 0) *
    if φ α z' = v' then (1 : ℝ) else 0) = b z v * b z' v'

attribute [instance] Maps.fA Maps.nA

section Maps

variable {V V' : Type} [Fintype V] [Fintype V'] {b : KX V' → KX V → ℝ}

theorem exists_maps (hb : ∀ z, IsProb univ (b z)) (hr : ∀ z, IsRat (b z)) : Nonempty (Maps b) := by
  obtain ⟨R, h, hR, h1⟩ := exists_common hb hr
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have _ : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  -- the mean of a product of functions of the coordinates
  have key : ∀ F : KX V' → Fin R → ℝ, (Fintype.card (KX V' → Fin R) : ℝ)⁻¹ * ∑ α : KX V' → Fin R, ∏ w, F w (α w) =
      ∏ w, ((R : ℝ)⁻¹ * ∑ i, F w i) := fun F => by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin, prod_univ_sum,
      Fintype.piFinset_univ]
    push_cast
    rw [inv_pow]
  have h2 : ∀ z v, (R : ℝ)⁻¹ * ∑ i, (if h z i = v then (1 : ℝ) else 0) = b z v := fun z v => by
    rw [h1, inv_mul_cancel_left₀ hR']
  have h3 : (R : ℝ)⁻¹ * ∑ _i : Fin R, (1 : ℝ) = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hR']
  refine ⟨{ A := KX V' → Fin R, φ := fun α z => h z (α z), law1 := fun z v => ?_, law2 := fun z z' hz v v' => ?_ }⟩
  · have h4 := key fun w i => if w = z then (if h z i = v then 1 else 0) else 1
    rw [prod_eq_single z (fun w _ hw => by simp only [ite_eq_right hw]; exact h3) fun h5 =>
      absurd (mem_univ z) h5] at h4
    simp only [ite_true] at h4
    rw [h2] at h4
    rw [← h4]
    refine congrArg _ (sum_congr rfl fun α _ => ?_)
    rw [prod_eq_single z (fun w _ hw => ite_eq_right hw) fun h5 => absurd (mem_univ z) h5]
    exact (ite_eq_left rfl).symm
  · have h4 := key fun w i => if w = z then (if h z i = v then 1 else 0) else
      if w = z' then (if h z' i = v' then 1 else 0) else 1
    rw [prod_eq_mul z z' hz (fun w _ hw => by simp only [ite_eq_right hw.1, ite_eq_right hw.2]; exact h3)
      (fun h5 => absurd (mem_univ z) h5) fun h5 => absurd (mem_univ z') h5] at h4
    simp only [ite_true, ite_eq_right (Ne.symm hz)] at h4
    rw [h2, h2] at h4
    rw [← h4]
    refine congrArg _ (sum_congr rfl fun α _ => ?_)
    rw [prod_eq_mul z z' hz (fun w _ hw => by rw [ite_eq_right hw.1, ite_eq_right hw.2])
      (fun h5 => absurd (mem_univ z) h5) fun h5 => absurd (mem_univ z') h5]
    simp only [ite_true, ite_eq_right (Ne.symm hz)]

variable (mp : Maps b)

theorem Maps.card_pos : (0 : ℝ) < Fintype.card mp.A := by exact_mod_cast Fintype.card_pos

/-- The values of the maps are charged by the measures. -/
theorem Maps.pos (α : mp.A) (z : KX V') : 0 < b z (mp.φ α z) := by
  rw [← mp.law1]
  refine mul_pos (inv_pos.2 mp.card_pos) (lt_of_lt_of_le one_pos ?_)
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun β => if mp.φ β z = mp.φ α z then (1 : ℝ) else 0)
    (fun β _ => ?_) (mem_univ α))
  · exact (ite_eq_left rfl).symm
  · split_ifs
    exacts [zero_le_one, le_rfl]

/-- The mean of a function of `φ_α(z)`. -/
theorem Maps.mean1 {E : Type*} [AddCommGroup E] [Module ℂ E] (z : KX V') (g : KX V → E) :
    ((Fintype.card mp.A : ℝ) : ℂ)⁻¹ • ∑ α, g (mp.φ α z) = ∑ v, ((b z v : ℝ) : ℂ) • g v := by
  have h1 : ∀ α, g (mp.φ α z) = ∑ v, (((if mp.φ α z = v then (1 : ℝ) else 0) : ℝ) : ℂ) • g v := fun α => by
    rw [sum_eq_single (mp.φ α z) (fun v _ hv => by rw [ite_eq_right (Ne.symm hv), Complex.ofReal_zero, zero_smul])
      fun h => absurd (mem_univ _) h, ite_eq_left rfl, Complex.ofReal_one, one_smul]
  rw [sum_congr rfl fun α _ => h1 α, sum_comm, smul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_smul, smul_smul, ← mp.law1 z v]
  push_cast
  rfl

/-- The mean of a function of `φ_α(z)` and `φ_α(z')`. -/
theorem Maps.mean2 {z z' : KX V'} (hz : z ≠ z') (g : KX V → KX V → ℂ) :
    ((Fintype.card mp.A : ℝ) : ℂ)⁻¹ * ∑ α, g (mp.φ α z) (mp.φ α z') =
      ∑ v, ∑ v', ((b z v : ℝ) : ℂ) * ((b z' v' : ℝ) : ℂ) * g v v' := by
  have h1 : ∀ α, g (mp.φ α z) (mp.φ α z') = ∑ v, ∑ v', (((if mp.φ α z = v then (1 : ℝ) else 0) *
      if mp.φ α z' = v' then (1 : ℝ) else 0 : ℝ) : ℂ) * g v v' := fun α => by
    rw [sum_eq_single (mp.φ α z) (fun v _ hv => sum_eq_zero fun v' _ => by
      rw [ite_eq_right (Ne.symm hv), zero_mul, Complex.ofReal_zero, zero_mul]) fun h => absurd (mem_univ _) h,
      sum_eq_single (mp.φ α z') (fun v _ hv => by
        rw [ite_eq_right (Ne.symm hv), mul_zero, Complex.ofReal_zero, zero_mul])
      fun h => absurd (mem_univ _) h, ite_eq_left rfl, ite_eq_left rfl, mul_one, Complex.ofReal_one, one_mul]
  rw [sum_congr rfl fun α _ => h1 α, sum_comm, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun v' _ => ?_
  rw [← sum_mul, ← mul_assoc, ← Complex.ofReal_mul, ← mp.law2 z z' hz v v']
  push_cast
  rfl

/-- The maps as increasing maps. -/
def Maps.hom (h0 : b kbot = dir kbot) (h1 : b ktop = dir ktop) (α : mp.A) : KX V' →o KX V where
  toFun := mp.φ α
  monotone' x y hxy := by
    have h2 : mp.φ α kbot = kbot := by
      by_contra h
      have h3 := mp.pos α kbot
      rw [h0, dir_ne h] at h3
      exact lt_irrefl _ h3
    have h4 : mp.φ α ktop = ktop := by
      by_contra h
      have h3 := mp.pos α ktop
      rw [h1, dir_ne h] at h3
      exact lt_irrefl _ h3
    rcases hxy with h | h | h
    · rw [h]
    · rw [h, h2]
      exact kbot_le _
    · rw [h, h4]
      exact le_ktop _

theorem Maps.hom_bot (h0 : b kbot = dir kbot) (h1 : b ktop = dir ktop) (α : mp.A) : mp.hom h0 h1 α ⊥ = ⊥ := by
  by_contra h
  have h : ¬ mp.φ α kbot = kbot := h
  have h3 := mp.pos α kbot
  rw [h0, dir_ne h] at h3
  exact lt_irrefl _ h3

theorem Maps.hom_top (h0 : b kbot = dir kbot) (h1 : b ktop = dir ktop) (α : mp.A) : mp.hom h0 h1 α ⊤ = ⊤ := by
  by_contra h
  have h : ¬ mp.φ α ktop = ktop := h
  have h3 := mp.pos α ktop
  rw [h1, dir_ne h] at h3
  exact lt_irrefl _ h3

end Maps

end FinInv.Space
