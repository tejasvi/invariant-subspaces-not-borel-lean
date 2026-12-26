import FinInv.CompLatProj

/-!
# The operators `Ĝ` on `H`

The notation is that of `FinInv/CompLatLimit.lean` and `FinInv/CompLatRun.lean`. For an operator `G` on `E_n` let `Ĝ` be
the operator `Emt.hat n G` on `H`.

* `hat_add`, `hat_smul`, `hat_succ`: `Ĝ` depends linearly on `G`, and `Ĝ` is defined by the operator `Γ_n(G)` on
  `E_{n+1}`.
* `P_hat`: `P_n Ĝ = G P_n`, where `P_n` is the projection of `H` onto `E_n`. So `E_n` reduces `Ĝ`. It follows from the
  relation `(Ĝ)* = (G*)^` (`inner_hat`).
* `exists_poly_hat`: **Lemma 8.1**, the first part, of T. S. Tomar, "Compact lattices of invariant subspaces", version
  3, for the operators `G ∈ 𝒥(E_n)₁`: there is a polynomial `q` with `‖Ĝ - q(T)‖ ≤ (5/2) λ_n`. The estimate for `Ŝ_n` in
  the same lemma is `norm_ho_S_sub_le`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Filter Topology Polynomial FinInv.Base0 FinInv.Q81 ISP ISP.Base41 Classical

universe u

section Hat

variable {Sig : Set ℂ} {𝒯 : Tw Sig}

theorem gm_add {ι E E' : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'] (V : (PiLp 2 fun _ : ι => E) →ₗᵢ[ℂ] E')
    (G G' : E →L[ℂ] E) : gm V (G + G') = gm V G + gm V G' := cj_add V (bd fun _ => G) (bd fun _ => G')

theorem ch_add (n : ℕ) (G G' : 𝒯.E n →L[ℂ] 𝒯.E n) (m : ℕ) (h : n ≤ m) :
    ch 𝒯 n (G + G') m h = ch 𝒯 n G m h + ch 𝒯 n G' m h := by
  induction m, h using Nat.le_induction with
  | base => rw [ch_self, ch_self, ch_self]
  | succ m h ih =>
    rw [ch_succ (h := h), ch_succ (h := h), ch_succ (h := h), ih]
    exact gm_add _ _ _

theorem ch_smul (n : ℕ) (c : ℂ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (m : ℕ) (h : n ≤ m) :
    ch 𝒯 n (c • G) m h = c • ch 𝒯 n G m h := by
  induction m, h using Nat.le_induction with
  | base => rw [ch_self, ch_self]
  | succ m h ih =>
    rw [ch_succ (h := h), ch_succ (h := h), ih]
    exact gm_smul _ _ _

theorem ch_left (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (m : ℕ) (h : n + 1 ≤ m) :
    ch 𝒯 (n + 1) (gm (𝒯.V n) G) m h = ch 𝒯 n G m ((Nat.le_succ n).trans h) := by
  induction m, h using Nat.le_induction with
  | base =>
    have h1 := ch_succ 𝒯 n G n le_rfl
    rw [ch_self] at h1
    rw [ch_self]
    exact h1.symm
  | succ m h ih =>
    have h1 := ch_succ 𝒯 n G m ((Nat.le_succ n).trans h)
    rw [ch_succ (h := h), ih]
    exact h1.symm

theorem inner_gm {ι E E' : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'] (V : (PiLp 2 fun _ : ι => E) →ₗᵢ[ℂ] E')
    {G G' : E →L[ℂ] E} (h : ∀ x y, inner ℂ (G x) y = inner ℂ x (G' y)) (x y : E') :
    inner ℂ (gm V G x) y = inner ℂ x (gm V G' y) := by
  unfold gm
  rw [cj_apply, cj_apply, ← inner_iadj, ← inner_conj_symm x, ← inner_iadj, inner_conj_symm, PiLp.inner_apply,
    PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => h _ _

theorem inner_ch (n : ℕ) {G G' : 𝒯.E n →L[ℂ] 𝒯.E n} (h : ∀ x y, inner ℂ (G x) y = inner ℂ x (G' y)) (m : ℕ)
    (hm : n ≤ m) : ∀ x y, inner ℂ (ch 𝒯 n G m hm x) y = inner ℂ x (ch 𝒯 n G' m hm y) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [ch_self, ch_self]
    exact h
  | succ m hm ih =>
    rw [ch_succ (h := hm), ch_succ (h := hm)]
    exact inner_gm _ ih

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emt 𝒯 H)

theorem hat_add (n : ℕ) (G G' : 𝒯.E n →L[ℂ] 𝒯.E n) : e.hat n (G + G') = e.hat n G + e.hat n G' :=
  e.ext n fun m hm y => by
    rw [_root_.add_apply, e.hat_ι n _ m hm, e.hat_ι n _ m hm, e.hat_ι n _ m hm, ch_add, _root_.add_apply, map_add]

theorem hat_smul (n : ℕ) (c : ℂ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) : e.hat n (c • G) = c • e.hat n G :=
  e.ext n fun m hm y => by
    rw [_root_.smul_apply, e.hat_ι n _ m hm, e.hat_ι n _ m hm, ch_smul, _root_.smul_apply, map_smul]

theorem hat_sub (n : ℕ) (G G' : 𝒯.E n →L[ℂ] 𝒯.E n) : e.hat n (G - G') = e.hat n G - e.hat n G' := by
  have h1 : G - G' = G + (-1 : ℂ) • G' := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h1, hat_add, hat_smul, neg_one_smul, sub_eq_add_neg]

theorem hat_succ (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) : e.hat (n + 1) (gm (𝒯.V n) G) = e.hat n G :=
  e.ext (n + 1) fun m hm y => by
    rw [e.hat_ι (n + 1) _ m hm, e.hat_ι n _ m ((Nat.le_succ n).trans hm), ch_left]

/-- An approximation of `Γ_n(G)` on `E_{n+1}` gives an approximation of `Ĝ`. -/
theorem norm_hat_sub_le (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (A : 𝒯.E (n + 1) →L[ℂ] 𝒯.E (n + 1)) {a b : ℝ} {Q : H →L[ℂ] H}
    (h1 : ‖A - gm (𝒯.V n) G‖ ≤ a) (h2 : ‖e.hat (n + 1) A - Q‖ ≤ b) : ‖e.hat n G - Q‖ ≤ a + b := by
  have h3 : e.hat n G - Q = (e.hat (n + 1) A - Q) - e.hat (n + 1) (A - gm (𝒯.V n) G) := by
    rw [hat_sub, hat_succ]
    abel
  rw [h3, add_comm a]
  exact (norm_sub_le _ _).trans (add_le_add h2 ((e.norm_hat_le _ _).trans h1))

/-- The adjoint of `Ĝ`. -/
theorem inner_hat (n : ℕ) {G G' : 𝒯.E n →L[ℂ] 𝒯.E n} (h : ∀ x y, inner ℂ (G x) y = inner ℂ x (G' y)) (x y : H) :
    inner ℂ (e.hat n G x) y = inner ℂ x (e.hat n G' y) := by
  refine e.closed_induction (p := fun x => inner ℂ (e.hat n G x) y = inner ℂ x (e.hat n G' y))
    (isClosed_eq (((e.hat n G).continuous).inner continuous_const) (continuous_id.inner continuous_const)) n
    (fun m hm x' => ?_) x
  -- the projection of `y` onto `E_m` is sufficient
  have h1 : ∀ A : 𝒯.E n →L[ℂ] 𝒯.E n, ∀ z : 𝒯.E m, e.P m (e.hat n A (e.ι m z)) = ch 𝒯 n A m hm z := fun A z => by
    rw [e.hat_ι n _ m hm, e.P_ι]
  refine e.closed_induction (p := fun y => inner ℂ (e.hat n G (e.ι m x')) y = inner ℂ (e.ι m x') (e.hat n G' y))
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner (e.hat n G').continuous)) m
    (fun k hk y' => ?_) y
  have h2 : ∃ x'' : 𝒯.E k, e.ι k x'' = e.ι m x' := by
    clear h1
    induction k, hk using Nat.le_induction with
    | base => exact ⟨x', rfl⟩
    | succ k hk ih =>
      obtain ⟨x'', hx⟩ := ih 0
      exact ⟨𝒯.J k x'', (e.ι_J k x'').trans hx⟩
  obtain ⟨x'', hx⟩ := h2
  rw [← hx, e.hat_ι n _ k (hm.trans hk), e.hat_ι n _ k (hm.trans hk), (e.ι k).inner_map_map, (e.ι k).inner_map_map]
  exact inner_ch n h k (hm.trans hk) x'' y'

/-- **`E_n` reduces `Ĝ`.** -/
theorem P_hat (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (y : H) : e.P n (e.hat n G y) = G (e.P n y) := by
  have h1 : ∀ x y, inner ℂ (ContinuousLinearMap.adjoint G x) y = inner ℂ x (G y) := fun x y =>
    ContinuousLinearMap.adjoint_inner_left G y x
  refine ext_inner_left ℂ fun x => ?_
  rw [e.inner_P, ← inner_hat e n h1, e.hat_self, ← e.inner_P, h1]

end Hat

section Poly

variable {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] {χ : ℕ → X → ℝ} [hχ : Fact (IsDetermining χ)]
  {Sig : Set ℂ} {ζ : ℕ → ℂ} {R : Run χ Sig ζ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (e : Emt R.tw H)

/-- The operator `Ĝ` for an operator on the level `n`. -/
noncomputable def ho (n : ℕ) (G : (R.st n).lv.E →L[ℂ] (R.st n).lv.E) : H →L[ℂ] H := e.hat n G

/-- **Lemma 8.1**, first part. -/
theorem exists_poly_hat (n : ℕ) {G : (R.st n).lv.E →L[ℂ] (R.st n).lv.E} (hG : G ∈ (R.st n).lv.lev.WW 2) :
    ∃ q : ℂ[X], ‖ho e n G - aeval e.T q‖ ≤ 5 / 2 * R.lam n := by
  obtain ⟨q, -, -, h1, h2⟩ := R.cert' e n (fun _ => G) fun _ => hG
  exact ⟨q, (norm_hat_sub_le (𝒯 := R.tw) e n G _ h1 h2).trans (le_of_eq (by ring))⟩

/-- For `S_n`. -/
theorem norm_ho_S_sub_le (n : ℕ) {z : ℂ[X]} (h0 : z.coeff 0 = 0) (hS : aeval (R.st n).lv.S z = (R.st n).lv.S) {η : ℝ}
    (hη : 0 ≤ η) (hz : ∀ w ∈ Sig, ‖z.eval w‖ ≤ η / 2) (hl : wt z * R.lam n ≤ η / 2) :
    ‖ho e n (R.st n).lv.S - aeval e.T z‖ ≤ η := by
  have h1 := e.cert n h0 le_rfl (by linarith) hz
  have h2 : aeval (R.tw.S n) z = (R.st n).lv.S := hS
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : wt z * R.tw.lam n ≤ η / 2 := hl
  linarith

end Poly

end FinInv.CompLat
