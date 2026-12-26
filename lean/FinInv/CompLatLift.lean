import FinInv.CompLatArray

/-!
# The coordinates of the lift

This file contains the change of coordinates in Lemma 3.2 of T. S. Tomar, "Compact lattices of invariant subspaces",
version 3. The estimate of the lemma is not in this file.

An array `Y` is given by coordinates `Φ : D^K ≃ Y`; the copy `k` has the row `row k` and the column `col k`. Let `j`
be a linear map of `D^M` into `Y` with range `F`. The rows and the columns that occur are indexed by `Option I` and
`Option J`; the element `none` takes the place of the indices `î₀` and `j₀` of the paper. The new space consists of
the families `w = (ν, π, κ, θ, g)`, `ν ∈ Y`, `π, κ_i, θ_{rs} ∈ D^M`, `g_{rc} ∈ D^K` (`Fam`), and the new coordinates
are `(ω, u, v)` with `ω, v_{rc} ∈ D^K`, `u_{rc} ∈ D^M` (`Crd`).

* `lift t`: the linear equivalence `(ω, u, v) ↦ w`, for `t ≠ 0`, with an explicit inverse.
* `omega_eq`: `Φ ω = ν - t⁻¹ j π - t ∑ C_c j θ`, where `C_c` is the projection onto the column `c`.
* `lift_lower`, `lift_upper`: the inclusion `Y ⊆ Ỹ` is compatible. A vector of `Y` in a set of rows has new
  coordinates in the same set of rows, and the component `ν` of a vector in a set of columns lies in the same set of
  columns.
* `lift_comm`: operators that act on the copies pass through the change of coordinates.
* `yLift`: the same map with values in the Hilbert space `YSp A E K̃₀ D` of an array, so that it can be used for an
  `Arr`. According to the paper, Lemma 3.2 is a variant of Lemma 3.1 of W. Yuan and Z. Ren (Hexagon 2612.04896), with
  the same proof.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

section Raw

variable {K M I J P D Y : Type} [Fintype K] [Fintype M] [Fintype I] [Fintype J] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup Y] [Module ℂ Y]

open Classical in
/-- The components at the copies with the property `p`. -/
noncomputable def ms (p : K → Prop) : (K → D) →ₗ[ℂ] (K → D) where
  toFun x k := if p k then x k else 0
  map_add' x y := funext fun k => by
    change (if p k then x k + y k else 0) = (if p k then x k else 0) + if p k then y k else 0
    split_ifs
    · rfl
    · exact (add_zero 0).symm
  map_smul' c x := funext fun k => by
    change (if p k then c • x k else 0) = c • if p k then x k else 0
    split_ifs
    · rfl
    · exact (smul_zero c).symm

theorem ms_neg {p : K → Prop} {k : K} (h : ¬ p k) (x : K → D) : ms p x k = 0 := ite_eq_right h

theorem ms_pos {p : K → Prop} {k : K} (h : p k) (x : K → D) : ms p x k = x k := ite_eq_left h

/-- The families `(ν, π, κ, θ, g)`. -/
abbrev Fam (K M I J D Y : Type) : Type :=
  Y × (M → D) × (I → M → D) × (Option I × J → M → D) × (Option I × Option J → K → D)

/-- The new coordinates `(ω, u, v)`. -/
abbrev Crd (K M I J D : Type) : Type := (K → D) × (Option I × Option J → M → D) × (Option I × Option J → K → D)

variable (Φ : (K → D) ≃ₗ[ℂ] Y) (j : (M → D) →ₗ[ℂ] Y) (row col : K → P) (ρ : Option I → P) (γ : Option J → P)

/-- The sum `∑ C_c j u_{rc}`, in the coordinates of `Y`. -/
noncomputable def su : (Option I × Option J → M → D) →ₗ[ℂ] (K → D) where
  toFun u := ∑ q, ms (fun k => col k = γ q.2) (Φ.symm (j (u q)))
  map_add' u u' := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c u := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

theorem su_apply (u : Option I × Option J → M → D) :
    su Φ j col γ u = ∑ q, ms (fun k => col k = γ q.2) (Φ.symm (j (u q))) := rfl

/-- The elements `σ_r` in terms of `π` and `κ`. -/
noncomputable def sig (t : ℂ) (π : M → D) (κ : I → M → D) : Option I → M → D
  | none => t⁻¹ • π - ∑ i, (t ^ 2)⁻¹ • κ i
  | some i => (t ^ 2)⁻¹ • κ i

/-- The elements `u_{rc}` in terms of `σ` and `θ`. -/
noncomputable def uu' (t : ℂ) (σ : Option I → M → D) (θ : Option I × J → M → D) : Option I × Option J → M → D
  | (r, none) => σ r
  | (r, some c) => σ r + t • θ (r, c)

/-- The map `(ω, u, v) ↦ (ν, π, κ, θ, g)`. -/
noncomputable def fwd (t : ℂ) (x : Crd K M I J D) : Fam K M I J D Y :=
  (Φ (x.1 + su Φ j col γ x.2.1), t • ∑ r, x.2.1 (r, none), fun i => t ^ 2 • x.2.1 (some i, none),
    fun q => t⁻¹ • (x.2.1 (q.1, some q.2) - x.2.1 (q.1, none)),
    fun q => (t ^ 2)⁻¹ • (x.2.2 q - ms (fun k => row k = ρ q.1) x.1))

/-- The inverse map. -/
noncomputable def bwd (t : ℂ) (w : Fam K M I J D Y) : Crd K M I J D :=
  let u := uu' t (sig t w.2.1 w.2.2.1) w.2.2.2.1
  let ω := Φ.symm w.1 - su Φ j col γ u
  (ω, u, fun q => t ^ 2 • w.2.2.2.2 q + ms (fun k => row k = ρ q.1) ω)

theorem uu_fwd {t : ℂ} (ht : t ≠ 0) (x : Crd K M I J D) :
    uu' t (sig t (fwd Φ j row col ρ γ t x).2.1 (fwd Φ j row col ρ γ t x).2.2.1) (fwd Φ j row col ρ γ t x).2.2.2.1 =
      x.2.1 := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have h1 : ∀ r, sig t (fwd Φ j row col ρ γ t x).2.1 (fwd Φ j row col ρ γ t x).2.2.1 r = x.2.1 (r, none) := fun r => by
    cases r with
    | none =>
      change t⁻¹ • t • ∑ r, x.2.1 (r, none) - ∑ i, (t ^ 2)⁻¹ • t ^ 2 • x.2.1 (some i, none) = _
      simp only [inv_smul_smul₀ ht, inv_smul_smul₀ ht2]
      rw [Fintype.sum_option, add_sub_cancel_right]
    | some i => exact inv_smul_smul₀ ht2 _
  refine funext fun ⟨r, c⟩ => ?_
  cases c with
  | none => exact h1 r
  | some c =>
    change sig t _ _ r + t • t⁻¹ • (x.2.1 (r, some c) - x.2.1 (r, none)) = _
    rw [h1, smul_inv_smul₀ ht, add_sub_cancel]

/-- **The change of coordinates.** -/
noncomputable def lift {t : ℂ} (ht : t ≠ 0) : Crd K M I J D ≃ₗ[ℂ] Fam K M I J D Y where
  toFun := fwd Φ j row col ρ γ t
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · change Φ (x.1 + y.1 + su Φ j col γ (x.2.1 + y.2.1)) = Φ (x.1 + su Φ j col γ x.2.1) + Φ (y.1 + su Φ j col γ y.2.1)
      rw [map_add (su Φ j col γ), ← map_add Φ]
      congr 1
      abel
    · change t • ∑ r, (x.2.1 (r, none) + y.2.1 (r, none)) = t • ∑ r, x.2.1 (r, none) + t • ∑ r, y.2.1 (r, none)
      rw [Finset.sum_add_distrib, smul_add]
    · exact funext fun i => smul_add _ _ _
    · refine funext fun q => ?_
      change t⁻¹ • (x.2.1 (q.1, some q.2) + y.2.1 (q.1, some q.2) - (x.2.1 (q.1, none) + y.2.1 (q.1, none))) =
        t⁻¹ • (x.2.1 (q.1, some q.2) - x.2.1 (q.1, none)) + t⁻¹ • (y.2.1 (q.1, some q.2) - y.2.1 (q.1, none))
      rw [← smul_add]
      congr 1
      abel
    · refine funext fun q => ?_
      change (t ^ 2)⁻¹ • (x.2.2 q + y.2.2 q - ms _ (x.1 + y.1)) =
        (t ^ 2)⁻¹ • (x.2.2 q - ms _ x.1) + (t ^ 2)⁻¹ • (y.2.2 q - ms _ y.1)
      rw [← smul_add, map_add]
      congr 1
      abel
  map_smul' c x := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · change Φ (c • x.1 + su Φ j col γ (c • x.2.1)) = c • Φ (x.1 + su Φ j col γ x.2.1)
      rw [map_smul, ← smul_add, map_smul]
    · change t • ∑ r, c • x.2.1 (r, none) = c • t • ∑ r, x.2.1 (r, none)
      rw [← Finset.smul_sum, smul_comm]
    · exact funext fun i => smul_comm (t ^ 2) c (x.2.1 (some i, none))
    · refine funext fun q => ?_
      change t⁻¹ • (c • x.2.1 (q.1, some q.2) - c • x.2.1 (q.1, none)) =
        c • t⁻¹ • (x.2.1 (q.1, some q.2) - x.2.1 (q.1, none))
      rw [← smul_sub, smul_comm]
    · refine funext fun q => ?_
      change (t ^ 2)⁻¹ • (c • x.2.2 q - ms _ (c • x.1)) = c • (t ^ 2)⁻¹ • (x.2.2 q - ms _ x.1)
      rw [map_smul, ← smul_sub, smul_comm]
  invFun := bwd Φ j row col ρ γ t
  left_inv x := by
    have h1 := uu_fwd Φ j row col ρ γ ht x
    have h2 : (bwd Φ j row col ρ γ t (fwd Φ j row col ρ γ t x)).1 = x.1 := by
      change Φ.symm (Φ (x.1 + su Φ j col γ x.2.1)) - su Φ j col γ (uu' t _ _) = _
      rw [h1, LinearEquiv.symm_apply_apply, add_sub_cancel_right]
    refine Prod.ext h2 (Prod.ext h1 (funext fun q => ?_))
    change t ^ 2 • (t ^ 2)⁻¹ • (x.2.2 q - ms _ x.1) + ms _ (bwd Φ j row col ρ γ t (fwd Φ j row col ρ γ t x)).1 = _
    rw [h2, smul_inv_smul₀ (pow_ne_zero 2 ht), sub_add_cancel]
  right_inv w := by
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · exact (congrArg Φ (sub_add_cancel _ _)).trans (LinearEquiv.apply_symm_apply _ _)
    · change t • ∑ r, sig t w.2.1 w.2.2.1 r = _
      rw [Fintype.sum_option]
      change t • (t⁻¹ • w.2.1 - ∑ i, (t ^ 2)⁻¹ • w.2.2.1 i + ∑ i, (t ^ 2)⁻¹ • w.2.2.1 i) = _
      rw [sub_add_cancel, smul_inv_smul₀ ht]
    · exact funext fun i => smul_inv_smul₀ ht2 _
    · refine funext fun q => ?_
      change t⁻¹ • (sig t w.2.1 w.2.2.1 q.1 + t • w.2.2.2.1 (q.1, q.2) - sig t w.2.1 w.2.2.1 q.1) = _
      rw [add_sub_cancel_left, inv_smul_smul₀ ht]
    · exact funext fun q => (congrArg ((t ^ 2)⁻¹ • ·) (add_sub_cancel_right _ _)).trans (inv_smul_smul₀ ht2 _)

/-! ### The formula for `ω` -/

/-- The map `γ` is injective, and every column that occurs is a value of `γ`. -/
def Cols : Prop := Function.Injective γ ∧ ∀ k, ∃ c, γ c = col k

theorem sum_ms (hγ : Cols col γ) (x : K → D) : ∑ c, ms (fun k => col k = γ c) x = x := by
  refine funext fun k => ?_
  rw [Finset.sum_apply]
  obtain ⟨c, hc⟩ := hγ.2 k
  rw [Finset.sum_eq_single c]
  · exact ms_pos (p := fun k => col k = γ c) hc.symm x
  · exact fun c' _ hc' => ms_neg (p := fun k => col k = γ c') (fun h => hc' (hγ.1 (h.symm.trans hc.symm))) x
  · exact fun h => absurd (Finset.mem_univ c) h

/-- **The formula** `Φ ω = ν - t⁻¹ j π - t ∑ C_c j θ`. -/
theorem omega_eq (hγ : Cols col γ) {t : ℂ} (ht : t ≠ 0) (w : Fam K M I J D Y) :
    Φ ((lift Φ j row col ρ γ ht).symm w).1 = w.1 - t⁻¹ • j w.2.1 -
      t • ∑ q : Option I × J, Φ (ms (fun k => col k = γ (some q.2)) (Φ.symm (j (w.2.2.2.1 q)))) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = sig t w.2.1 w.2.2.1 := ⟨_, rfl⟩
  have h1 : ∑ r, σ r = t⁻¹ • w.2.1 := by
    rw [Fintype.sum_option, hσ]
    exact sub_add_cancel _ _
  have h2 : su Φ j col γ (uu' t σ w.2.2.2.1) = Φ.symm (j (∑ r, σ r)) +
      t • ∑ q : Option I × J, ms (fun k => col k = γ (some q.2)) (Φ.symm (j (w.2.2.2.1 q))) := by
    rw [su_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, map_sum, map_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← sum_ms col γ hγ (Φ.symm (j (σ r))), Fintype.sum_option, Fintype.sum_option, add_assoc, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun c _ => ?_)
    change ms _ (Φ.symm (j (σ r + t • w.2.2.2.1 (r, c)))) = _
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul]
  change Φ (Φ.symm w.1 - su Φ j col γ (uu' t (sig t w.2.1 w.2.2.1) w.2.2.2.1)) = _
  rw [← hσ, h2, h1, map_sub, map_add, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_smul, map_smul,
    map_sum, sub_add_eq_sub_sub]

/-! ### Compatibility -/

/-- The inclusion of `Y`. -/
def incl (y : Y) : Fam K M I J D Y := (y, 0, 0, 0, 0)

/-- **Rows.** A vector of `Y` in the rows with the property `Q` has new coordinates in these rows. The rows of the new
copies are `a (r, c)` for `u` and `ρ r` for `v`. -/
theorem lift_lower {t : ℂ} (ht : t ≠ 0) (a : Option I × Option J → P) (Q : P → Prop) {x : K → D}
    (hx : ∀ k, ¬ Q (row k) → x k = 0) : ∃ x' : Crd K M I J D, lift Φ j row col ρ γ ht x' = incl (Φ x) ∧
      (∀ k, ¬ Q (row k) → x'.1 k = 0) ∧ (∀ q m, ¬ Q (a q) → x'.2.1 q m = 0) ∧
        ∀ q k, ¬ Q (ρ q.1) → x'.2.2 q k = 0 := by
  refine ⟨(x, 0, fun q => ms (fun k => row k = ρ q.1) x), ?_, hx, fun _ _ _ => rfl, fun q k hq => ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · change Φ (x + su Φ j col γ 0) = Φ x
      rw [map_zero, add_zero]
    · change t • ∑ r : Option I, (0 : M → D) = 0
      rw [Finset.sum_const_zero, smul_zero]
    · exact funext fun i => smul_zero _
    · refine funext fun q => ?_
      change t⁻¹ • ((0 : M → D) - 0) = 0
      rw [sub_zero, smul_zero]
    · refine funext fun q => ?_
      change (t ^ 2)⁻¹ • (ms (fun k => row k = ρ q.1) x - ms (fun k => row k = ρ q.1) x) = 0
      rw [sub_self, smul_zero]
  · by_cases h : row k = ρ q.1
    · exact (ms_pos (p := fun k => row k = ρ q.1) h x).trans (hx k (h ▸ hq))
    · exact ms_neg (p := fun k => row k = ρ q.1) h x

/-- **Columns.** If the new coordinates are in the columns with the property `Q`, then so is the component `ν`. The
columns of the new copies are `γ c` for `u` and `b (r, c)` for `v`. -/
theorem lift_upper {t : ℂ} (ht : t ≠ 0) (Q : P → Prop) {x : Crd K M I J D} (h1 : ∀ k, ¬ Q (col k) → x.1 k = 0)
    (h2 : ∀ q m, ¬ Q (γ q.2) → x.2.1 q m = 0) :
    ∃ x₀ : K → D, (∀ k, ¬ Q (col k) → x₀ k = 0) ∧ (lift Φ j row col ρ γ ht x).1 = Φ x₀ := by
  refine ⟨x.1 + su Φ j col γ x.2.1, fun k hk => ?_, rfl⟩
  rw [Pi.add_apply, h1 k hk, zero_add, su_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases h : col k = γ q.2
  · have h3 : x.2.1 q = 0 := funext fun m => h2 q m (h ▸ hk)
    rw [h3, map_zero, map_zero, map_zero]
    rfl
  · exact ms_neg (p := fun k => col k = γ q.2) h _

/-- Operators that act on every copy of `D` by an operator that depends on the copy (on its type, for an array) pass
through the change of coordinates if they pass through `Φ` and `j`. -/
theorem lift_comm {t : ℂ} (ht : t ≠ 0) (a : K → D →ₗ[ℂ] D) (a' : M → D →ₗ[ℂ] D) (A : Y →ₗ[ℂ] Y)
    (hΦ : ∀ x : K → D, Φ (fun k => a k (x k)) = A (Φ x))
    (hj : ∀ x : M → D, j (fun m => a' m (x m)) = A (j x)) (x : Crd K M I J D) :
    lift Φ j row col ρ γ ht (fun k => a k (x.1 k), fun q m => a' m (x.2.1 q m), fun q k => a k (x.2.2 q k)) =
      (A (lift Φ j row col ρ γ ht x).1, fun m => a' m ((lift Φ j row col ρ γ ht x).2.1 m),
        fun i m => a' m ((lift Φ j row col ρ γ ht x).2.2.1 i m),
        fun q m => a' m ((lift Φ j row col ρ γ ht x).2.2.2.1 q m),
        fun q k => a k ((lift Φ j row col ρ γ ht x).2.2.2.2 q k)) := by
  have hms : ∀ (p : K → Prop) (x : K → D), ms p (fun k => a k (x k)) = fun k => a k (ms p x k) := fun p x =>
    funext fun k => by
      by_cases h : p k
      · rw [ms_pos h, ms_pos h]
      · rw [ms_neg h, ms_neg h, map_zero]
  have hsymm : ∀ y, Φ.symm (A y) = fun k => a k (Φ.symm y k) := fun y => by
    rw [LinearEquiv.symm_apply_eq, hΦ, LinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · change Φ ((fun k => a k (x.1 k)) + su Φ j col γ (fun q m => a' m (x.2.1 q m))) = A (Φ (x.1 + su Φ j col γ x.2.1))
    rw [← hΦ]
    congr 1
    refine funext fun k => ?_
    rw [Pi.add_apply, Pi.add_apply, map_add, su_apply, su_apply, Finset.sum_apply, Finset.sum_apply, map_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun q _ => ?_)
    rw [hj, hsymm, hms]
  · refine funext fun m => ?_
    change (t • ∑ r, fun m => a' m (x.2.1 (r, none) m)) m = a' m ((t • ∑ r, x.2.1 (r, none)) m)
    rw [Pi.smul_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply, map_smul, map_sum]
  · exact funext fun i => funext fun m => (map_smul (a' m) _ _).symm
  · refine funext fun q => funext fun m => ?_
    change t⁻¹ • (a' m (x.2.1 (q.1, some q.2) m) - a' m (x.2.1 (q.1, none) m)) =
      a' m (t⁻¹ • (x.2.1 (q.1, some q.2) m - x.2.1 (q.1, none) m))
    rw [map_smul, map_sub]
  · refine funext fun q => funext fun k => ?_
    change (t ^ 2)⁻¹ • (a k (x.2.2 q k) - ms (fun k => row k = ρ q.1) (fun k => a k (x.1 k)) k) =
      a k ((t ^ 2)⁻¹ • (x.2.2 q k - ms (fun k => row k = ρ q.1) x.1 k))
    rw [hms, map_smul, map_sub]

end Raw

/-! ### The Hilbert space -/

section Hilb

variable {K K₀ M I J P A E D : Type} [Fintype K] [Fintype K₀] [Fintype M] [Fintype I] [Fintype J] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-- The new copies. -/
abbrev LK (K M I J : Type) : Type := K ⊕ ((Option I × Option J) × M) ⊕ ((Option I × Option J) × K)

/-- The new copies in the orthogonal complement of `E^A`. -/
abbrev LK₀ (K K₀ M I J : Type) : Type :=
  K₀ ⊕ M ⊕ (I × M) ⊕ ((Option I × J) × M) ⊕ ((Option I × Option J) × K)

/-- The families of coordinates. -/
def crdEquiv : (PiLp 2 fun _ : LK K M I J => D) ≃ₗ[ℂ] Crd K M I J D where
  toFun x := (fun k => x (.inl k), fun q m => x (.inr (.inl (q, m))), fun q k => x (.inr (.inr (q, k))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x := WithLp.toLp 2 (Sum.elim x.1 (Sum.elim (fun q => x.2.1 q.1 q.2) fun q => x.2.2 q.1 q.2))
  left_inv x := by
    refine PiLp.ext fun k => ?_
    rcases k with k | k | k <;> rfl
  right_inv _ := rfl

/-- The families as elements of the Hilbert space. -/
def famEquiv : Fam K M I J D (YSp A E K₀ D) ≃ₗ[ℂ] YSp A E (LK₀ K K₀ M I J) D where
  toFun w := WithLp.toLp 2 (w.1.fst, WithLp.toLp 2 (Sum.elim (fun k => w.1.snd k) (Sum.elim w.2.1 (Sum.elim
    (fun q => w.2.2.1 q.1 q.2) (Sum.elim (fun q => w.2.2.2.1 q.1 q.2) fun q => w.2.2.2.2 q.1 q.2)))))
  map_add' w w' := by
    refine congrArg (WithLp.toLp 2) (Prod.ext rfl (PiLp.ext fun k => ?_))
    rcases k with k | k | k | k | k <;> rfl
  map_smul' c w := by
    refine congrArg (WithLp.toLp 2) (Prod.ext rfl (PiLp.ext fun k => ?_))
    rcases k with k | k | k | k | k <;> rfl
  invFun y := (WithLp.toLp 2 (y.fst, WithLp.toLp 2 fun k => y.snd (.inl k)), fun m => y.snd (.inr (.inl m)),
    fun i m => y.snd (.inr (.inr (.inl (i, m)))), fun q m => y.snd (.inr (.inr (.inr (.inl (q, m))))),
    fun q k => y.snd (.inr (.inr (.inr (.inr (q, k))))))
  left_inv _ := rfl
  right_inv y := by
    refine congrArg (WithLp.toLp 2) (Prod.ext rfl (PiLp.ext fun k => ?_))
    rcases k with k | k | k | k | k <;> rfl

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ D]

/-- **The coordinates of the enlarged array.** -/
noncomputable def yLift (Φ : (PiLp 2 fun _ : K => D) ≃L[ℂ] YSp A E K₀ D)
    (j : (M → D) →ₗ[ℂ] YSp A E K₀ D) (row col : K → P) (ρ : Option I → P) (γ : Option J → P) {t : ℂ} (ht : t ≠ 0) :
    (PiLp 2 fun _ : LK K M I J => D) ≃L[ℂ] YSp A E (LK₀ K K₀ M I J) D :=
  ((crdEquiv.trans (lift ((WithLp.linearEquiv 2 ℂ (K → D)).symm.trans Φ.toLinearEquiv) j row col ρ γ ht)).trans
    famEquiv).toContinuousLinearEquiv

/-- The component of `yLift` in `E^A`. -/
theorem yLift_fst (Φ : (PiLp 2 fun _ : K => D) ≃L[ℂ] YSp A E K₀ D) (j : (M → D) →ₗ[ℂ] YSp A E K₀ D) (row col : K → P)
    (ρ : Option I → P) (γ : Option J → P) {t : ℂ} (ht : t ≠ 0) (x : PiLp 2 fun _ : LK K M I J => D) :
    (yLift Φ j row col ρ γ ht x).fst =
      (lift ((WithLp.linearEquiv 2 ℂ (K → D)).symm.trans Φ.toLinearEquiv) j row col ρ γ ht (crdEquiv x)).1.fst := rfl

end Hilb

end FinInv.CompLat
