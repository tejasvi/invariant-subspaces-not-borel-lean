import FinInv.ContLatLevel

/-!
# Sequences of levels with changing index sets

`CTower Σ L` is a sequence of levels with labels, whose index sets can be different, and with links that are steps. The
isometry `J_{n,m} : E_n → E_m` is the composition of the isometries `J` of the links (`CTower.JJ`). A tower is
constructed in `FinInv/ContLatSched.lean`.

* `JJ_block`: `J_{n,m}` maps the block `i` into the block that belongs to `i`.
* `descent`: for `u ∈ E_n` orthogonal to the blocks with `low i ≤ f` there is a vector of `E_m` orthogonal to the blocks
  with `low i ≤ f` of `E_m` within `(∏ (1 + β_l) - 1) ‖u‖` of `J_{n,m} u`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.ContLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP.Base41

universe u

variable {L : Type u} [CompleteLattice L] {Sig : Set ℂ}

/-- A sequence of levels with steps between them. -/
structure CTower (Sig : Set ℂ) (L : Type u) [CompleteLattice L] where
  /-- The levels. -/
  lev : ℕ → CLevel L
  /-- The numbers `λ_n`. -/
  lam : ℕ → ℝ
  /-- The errors `β_n`. -/
  β : ℕ → ℝ
  /-- The links. -/
  K : ∀ n, CLink (lev n) (lev (n + 1))
  step : ∀ n, CStep Sig n (lev n) (lam n) (β n) (lev (n + 1)) (lam (n + 1)) (K n)
  β_nonneg : ∀ n, 0 ≤ β n

variable (𝒯 : CTower Sig L)

/-- The isometry `J_{n,m}`. -/
noncomputable def CTower.JJ (n m : ℕ) (h : n ≤ m) : (𝒯.lev n).lv.E →ₗᵢ[ℂ] (𝒯.lev m).lv.E :=
  Nat.leRec (motive := fun m _ => (𝒯.lev n).lv.E →ₗᵢ[ℂ] (𝒯.lev m).lv.E) LinearIsometry.id
    (fun k _ g => (𝒯.K k).J.comp g) h

/-- The map of the index sets. -/
def CTower.incl (n m : ℕ) (h : n ≤ m) : (𝒯.lev n).I → (𝒯.lev m).I :=
  Nat.leRec (motive := fun m _ => (𝒯.lev n).I → (𝒯.lev m).I) id (fun k _ g i => (𝒯.K k).inc (g i)) h

theorem CTower.JJ_self (n : ℕ) (x : (𝒯.lev n).lv.E) : 𝒯.JJ n n le_rfl x = x :=
  DFunLike.congr_fun (Nat.leRec_self (motive := fun m _ => (𝒯.lev n).lv.E →ₗᵢ[ℂ] (𝒯.lev m).lv.E) _ _) x

theorem CTower.JJ_succ (n m : ℕ) (h : n ≤ m) (x : (𝒯.lev n).lv.E) :
    𝒯.JJ n (m + 1) (h.trans (Nat.le_succ m)) x = (𝒯.K m).J (𝒯.JJ n m h x) :=
  DFunLike.congr_fun (Nat.leRec_succ (motive := fun m _ => (𝒯.lev n).lv.E →ₗᵢ[ℂ] (𝒯.lev m).lv.E) _ _ h) x

theorem CTower.incl_self (n : ℕ) (i : (𝒯.lev n).I) : 𝒯.incl n n le_rfl i = i :=
  congrFun (Nat.leRec_self (motive := fun m _ => (𝒯.lev n).I → (𝒯.lev m).I) _ _) i

theorem CTower.incl_succ (n m : ℕ) (h : n ≤ m) (i : (𝒯.lev n).I) :
    𝒯.incl n (m + 1) (h.trans (Nat.le_succ m)) i = (𝒯.K m).inc (𝒯.incl n m h i) :=
  congrFun (Nat.leRec_succ (motive := fun m _ => (𝒯.lev n).I → (𝒯.lev m).I) _ _ h) i

theorem CTower.lab_incl (n m : ℕ) (h : n ≤ m) (i : (𝒯.lev n).I) : (𝒯.lev m).lab (𝒯.incl n m h i) = (𝒯.lev n).lab i := by
  induction m, h using Nat.le_induction with
  | base => rw [𝒯.incl_self]
  | succ m h ih => rw [𝒯.incl_succ n m h, (𝒯.step m).lab_inc, ih]

theorem CTower.JJ_block (n m : ℕ) (h : n ≤ m) {i : (𝒯.lev n).I} {x : (𝒯.lev n).lv.E}
    (hx : (𝒯.lev n).lv.lev.pr i x = x) :
    (𝒯.lev m).lv.lev.pr (𝒯.incl n m h i) (𝒯.JJ n m h x) = 𝒯.JJ n m h x := by
  induction m, h using Nat.le_induction with
  | base => rw [𝒯.incl_self, 𝒯.JJ_self, hx]
  | succ m h ih =>
    rw [𝒯.incl_succ n m h, 𝒯.JJ_succ n m h]
    exact (𝒯.step m).block _ _ ih

/-- Orthogonality to the blocks with `low i ≤ f` is preserved, up to small errors. -/
theorem CTower.descent (f : L) (n m : ℕ) (h : n ≤ m) {u : (𝒯.lev n).lv.E} (hu : (𝒯.lev n).Perp f u) :
    ∃ u', (𝒯.lev m).Perp f u' ∧ ‖u' - 𝒯.JJ n m h u‖ ≤ (∏ l ∈ Finset.Ico n m, (1 + 𝒯.β l) - 1) * ‖u‖ := by
  induction m, h using Nat.le_induction with
  | base =>
    exact ⟨u, hu, by
      rw [𝒯.JJ_self, sub_self, norm_zero, Finset.Ico_self, Finset.prod_empty, sub_self, zero_mul]⟩
  | succ m h ih =>
    obtain ⟨u₁, h1, h2⟩ := ih
    obtain ⟨u₂, h3, h4⟩ := (𝒯.step m).perp f u₁ h1
    refine ⟨u₂, h3, ?_⟩
    set p := ∏ l ∈ Finset.Ico n m, (1 + 𝒯.β l) with hp
    have h5 : ‖u₁‖ ≤ p * ‖u‖ := by
      have h6 : ‖u₁‖ ≤ ‖u₁ - 𝒯.JJ n m h u‖ + ‖𝒯.JJ n m h u‖ := by
        simpa using norm_add_le (u₁ - 𝒯.JJ n m h u) (𝒯.JJ n m h u)
      rw [(𝒯.JJ n m h).norm_map] at h6
      linarith
    have e1 : u₂ - (𝒯.K m).J (𝒯.JJ n m h u) = (u₂ - (𝒯.K m).J u₁) + (𝒯.K m).J (u₁ - 𝒯.JJ n m h u) := by
      rw [map_sub]
      abel
    rw [𝒯.JJ_succ n m h, Finset.prod_Ico_succ_top h, ← hp, e1]
    refine (norm_add_le _ _).trans ?_
    rw [(𝒯.K m).J.norm_map]
    have h7 := mul_le_mul_of_nonneg_left h5 (𝒯.β_nonneg m)
    linarith

end FinInv.ContLat
