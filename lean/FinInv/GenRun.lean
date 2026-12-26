import FinInv.SpaceFam
import FinInv.SpaceCopies

/-!
# Copies and the exclusion for arbitrary finite lattices

The recursion in `FinInv/SpaceRun.lean` is made for lattices whose elements different from `0` and `1` are incomparable.
This file contains the parts of the theory of the limit operator that do not depend on the form of the lattices, for a
sequence of arbitrary finite lattices `P_n` and increasing maps `φ_α : P_{n+1} → P_n`. The statements and the proofs are
those of `FinInv/SpaceRun.lean`, `FinInv/SpaceCopies.lean` and of `FinInv/SpaceExcl.lean` in the Lean record of
"Operators with a prescribed space of invariant subspaces", and the credits are given there.

* `GT Sig`: the lattices, the maps, the levels `E_n` over `P_n`, the numbers `λ_n` and the steps, with the properties
  of `next4` (`FinInv/SpaceFam.lean`) that are used. `GT.tw`: the tower (`FinInv/CompLatLimit.lean`). `e : Emt R.tw H`
  is a limit space. That the maps preserve `0` and `1` is not a field, but it follows: by the field `fam` for the
  elements `0` and `1` and `λ_n < 1`, the space of `φ_α(0)` in `E_n` is `0` and that of `φ_α(1)` is `E_n`. Not
  contained in `GT` are the growth of the dimension of the blocks, the condition on the diagonal entries for a
  prescribed spectrum, and the parts (e) and (g) of the step.
* `GT.cert'`, `io`, `pj`: families of operators on the copies are approximated by polynomials in `T`; the inclusion of
  `E_n` and its adjoint.
* `GT.Cp m d`, `GT.cm`: the copies of `E_m` in `E_{m+d}` and their maps `P_{m+d} → P_m`. `jl`: the vector with given
  components in the copies. `sp_jl`: the projections of `E_{m+d}` act on the copies almost as the projections of `E_m`.
* `sp`, `pp`: the projection `p_a` of `E_n` for `a ∈ P_n`, as an operator on `E_n` for both signs, and as an operator
  on `H`: onto the lower space of `a` for even `n` and onto the upper space for odd `n`.
* `mean_near`: the compression of the projection `p_a`, `a ∈ P_{m+d}`, to `E_m` is close to the mean of the projections
  `p_{φ_c(a)}` over the copies `c`.
* `exists_not_far`: if `w` is orthogonal to `q(T)v` for all polynomials `q`, then there are elements `a` of
  arbitrarily late lattices such that `v` is close to the lower space of `a`, and `w` is close to the orthogonal
  complement of the upper space of `a`.
* `exists_cluster`: a sequence of such elements, for which the projections `p_a` satisfy `p_a v → v` and `p_a w → 0`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Gen

open Filter Topology FinInv.Base0 FinInv.Q81 FinInv.CompLat ISP ISP.Base41 Classical Polynomial

/-- The recursion over arbitrary finite lattices, with the properties that are used. -/
structure GT (Sig : Set ℂ) where
  /-- The lattices. -/
  P : ℕ → Type
  [lat : ∀ n, Lattice (P n)]
  [bo : ∀ n, BoundedOrder (P n)]
  [fP : ∀ n, Fintype (P n)]
  /-- The index sets. -/
  A : ℕ → Type
  [fA : ∀ n, Fintype (A n)]
  [nA : ∀ n, Nonempty (A n)]
  /-- The maps. -/
  φ : ∀ n, A n → P (n + 1) →o P n
  /-- The levels. -/
  lv : ∀ n, Lv (Om (P n))
  /-- The numbers `λ_n`. -/
  lam : ℕ → ℝ
  /-- The isometries of the copies. -/
  V : ∀ n, (PiLp 2 fun _ : Bool × A n => (lv n).E) →ₗᵢ[ℂ] (lv (n + 1)).E
  /-- The index sets of the diagonal parts. -/
  κ : ℕ → Type
  [fκ : ∀ n, Fintype (κ n)]
  /-- The vectors of the diagonal parts. -/
  r : ∀ n, κ n → (lv (n + 1)).E
  /-- The entries of the diagonal parts. -/
  ν : ∀ n, κ n → ℂ
  lam_pos : ∀ n, 0 < lam n
  pow : ∀ n, lam n ≤ (1 / 2) ^ (n + 6)
  kap : ∀ n, (1 + ∑ p, ‖(lv n).lev.pr p‖) * lam n ≤ (1 / 2) ^ (n + 6)
  small : ∀ n, 2 * ((lv n).d : ℝ) * lam n ≤ (((n : ℝ) + 1) ^ (lv n).d)⁻¹
  half : ∀ n, lam (n + 1) ≤ lam n / 2
  ortho : ∀ n, Orthonormal ℂ (r n)
  range : ∀ n k, iadj (V n) (r n k) = 0
  full : ∀ n, Full (V n) (r n)
  mem : ∀ n k, ν n k ∈ Sig
  near : ∀ n, ‖(lv (n + 1)).S - (gm (V n) (lv n).S + dgo (r n) (ν n))‖ ≤ lam n / 2
  disc : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8
  lift : ∀ n, ∃ C : ℝ, 0 < C ∧ C * lam (n + 1) ≤ lam n ∧ ∀ G : Bool × A n → (lv n).E →L[ℂ] (lv n).E,
    (∀ i, G i ∈ (lv n).lev.WW 2) → ∃ q : ℂ[X], Polynomial.X ^ 2 ∣ q ∧ wt q ≤ C ∧ (∀ z ∈ Sig, ‖q.eval z‖ ≤ lam n) ∧
      aeval (lv (n + 1)).S q ∈ (lv (n + 1)).lev.WW 2 ∧ ‖aeval (lv (n + 1)).S q - cj (V n) (bd G)‖ ≤ lam n / 2
  test : ∀ n, Even n → ∃ μ : ℝ, 0 < μ ∧ 4 * lam (n + 1) ≤ μ * lam n ^ 2 ∧
    ∀ (R : ℝ) (v w : (lv n).E) (x y : (lv (n + 1)).E), ‖x‖ ≤ 1 / lam n → ‖y‖ ≤ 1 / lam n →
      ‖x - V n (cp fun _ => v)‖ ≤ R → ‖y - V n (cp fun _ => w)‖ ≤ R →
      (∀ a, (∀ g ∈ bl (lv (n + 1)).lev (Sel false a), √2 * R + lam n ≤ ‖V n (cp fun _ => v) - g‖) ∨
        ∀ g, (∀ u ∈ bl (lv (n + 1)).lev (Sel true a), inner ℂ g u = 0) → √2 * R + lam n ≤ ‖V n (cp fun _ => w) - g‖) →
      ∃ G ∈ (lv (n + 1)).lev.WW 2, μ ≤ (inner ℂ y (G x)).re
  fam : ∀ n, PF (lv n) (φ n) (sgn n) (lam n) (lv (n + 1)) (V n)

attribute [instance] GT.lat GT.bo GT.fP GT.fA GT.nA GT.fκ

variable {Sig : Set ℂ}

/-- The tower. -/
noncomputable def GT.tw (R : GT Sig) : Tw Sig where
  E n := (R.lv n).E
  S n := (R.lv n).S
  d n := (R.lv n).d
  d_pos n := (R.lv n).lev.pos
  pw n := (R.lv n).lev.pow
  nS n := (R.lv n).lev.norm.le
  K n := Bool × R.A n
  V := R.V
  κ := R.κ
  r := R.r
  ν := R.ν
  ortho := R.ortho
  range := R.range
  full := R.full
  mem := R.mem
  lam := R.lam
  lam_pos := R.lam_pos
  lam_zero_le := (R.pow 0).trans (pow_le_one₀ (by norm_num) (by norm_num))
  half := R.half
  near := R.near
  small := R.small
  disc := R.disc

theorem GT.lam_le (R : GT Sig) (n : ℕ) : R.lam n ≤ (1 / 2) ^ n :=
  (R.pow n).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

theorem GT.tendsto_lam (R : GT Sig) : Tendsto R.lam atTop (𝓝 0) :=
  squeeze_zero (fun n => (R.lam_pos n).le) R.lam_le (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem GT.sum_lam_le (R : GT Sig) {n m : ℕ} (h : n ≤ m) :
    ∑ j ∈ Finset.Ico n m, R.lam j ≤ 2 * R.lam n - 2 * R.lam m := by
  induction m, h using Nat.le_induction with
  | base => rw [Finset.Ico_self, Finset.sum_empty, sub_self]
  | succ m h ih =>
    rw [Finset.sum_Ico_succ_top h]
    linarith [R.half m]

section Limit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : GT Sig} (e : Emt R.tw H)

theorem sum_lam_le (n d : ℕ) : ∑ i ∈ Finset.range d, R.lam (n + i) ≤ 2 * R.lam n := by
  have h1 : ∑ i ∈ Finset.range d, R.lam (n + i) ≤ 2 * R.lam n - 2 * R.lam (n + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ]
      have h2 : R.lam (n + d + 1) ≤ R.lam (n + d) / 2 := R.half (n + d)
      have h3 : n + (d + 1) = n + d + 1 := rfl
      rw [h3]
      linarith
  linarith [R.lam_pos (n + d)]


/-- Families of operators in `𝒥(E_n)₁` on the copies are approximated by polynomials in `T`. -/
theorem GT.cert' (n : ℕ) (G : Bool × R.A n → (R.lv n).E →L[ℂ] (R.lv n).E)
    (hG : ∀ i, G i ∈ (R.lv n).lev.WW 2) : ∃ q : ℂ[X], Polynomial.X ^ 2 ∣ q ∧
      aeval (R.lv (n + 1)).S q ∈ (R.lv (n + 1)).lev.WW 2 ∧
      ‖aeval (R.lv (n + 1)).S q - cj (R.V n) (bd G)‖ ≤ R.lam n / 2 ∧
      ‖e.hat (n + 1) (aeval (R.lv (n + 1)).S q) - aeval e.T q‖ ≤ 2 * R.lam n := by
  obtain ⟨C, hC, h1, h2⟩ := (R.lift n)
  obtain ⟨q, q1, q2, q3, q4, q5⟩ := h2 G hG
  refine ⟨q, q1, q4, q5, ?_⟩
  have h3 := e.cert (n + 1) (X_pow_dvd_iff.1 q1 0 two_pos) q2 (R.lam_pos n).le q3
  have h4 : C * R.tw.lam (n + 1) ≤ R.lam n := h1
  refine h3.trans ?_
  linarith

/-- The inclusion of `E_n` into `E_{n+1}`. -/
noncomputable def GT.J (R : GT Sig) (n : ℕ) : (R.lv n).E →ₗᵢ[ℂ] (R.lv (n + 1)).E := jm (R.V n)

/-- The inclusion of `E_n` into `H`. -/
noncomputable def io (n : ℕ) : (R.lv n).E →ₗᵢ[ℂ] H := e.ι n

theorem io_J (n : ℕ) (x : (R.lv n).E) : io e (n + 1) (R.J n x) = io e n x := e.ι_J n x

theorem exists_lift {n m : ℕ} (h : n ≤ m) (x : (R.lv n).E) : ∃ x' : (R.lv m).E, io e m x' = io e n x := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨x, rfl⟩
  | succ m h ih =>
    obtain ⟨x', hx'⟩ := ih
    exact ⟨R.J m x', (io_J e m x').trans hx'⟩

/-- The adjoint of the inclusion. -/
noncomputable def pj (n : ℕ) : H →L[ℂ] (R.lv n).E := e.P n

theorem inner_pj (n : ℕ) (x : (R.lv n).E) (y : H) : inner ℂ x (pj e n y) = inner ℂ (io e n x) y := e.inner_P n x y

theorem inner_pj' (n : ℕ) (x : (R.lv n).E) (y : H) : inner ℂ (pj e n y) x = inner ℂ y (io e n x) := by
  rw [← inner_conj_symm, inner_pj, inner_conj_symm]

theorem pj_io (n : ℕ) (x : (R.lv n).E) : pj e n (io e n x) = x := e.P_ι n x

theorem norm_pj_le (n : ℕ) (y : H) : ‖pj e n y‖ ≤ ‖y‖ := e.norm_P_le n y

theorem exists_near (x : H) {ε : ℝ} (hε : 0 < ε) (N : ℕ) : ∃ n ≥ N, ∃ y : (R.lv n).E, ‖io e n y - x‖ < ε := by
  obtain ⟨n, hn⟩ := e.dense x ε hε
  obtain ⟨y, hy⟩ := hn (max n N) (le_max_left _ _)
  exact ⟨max n N, le_max_right _ _, y, hy⟩

/-- `P_n P_m = P_n` for `n ≤ m`. -/
theorem pj_pj {n m : ℕ} (h : n ≤ m) (w : H) : pj e n (io e m (pj e m w)) = pj e n w := by
  refine ext_inner_left ℂ fun u => ?_
  obtain ⟨u', hu⟩ := exists_lift e h u
  rw [inner_pj, inner_pj, ← hu, (io e m).inner_map_map, inner_pj]

theorem tendsto_io_pj (x : H) : Tendsto (fun n => io e n (pj e n x)) atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨m, -, y, hy⟩ := exists_near e x (half_pos hε) 0
  refine ⟨m, fun n hn => ?_⟩
  obtain ⟨y', hy'⟩ := exists_lift e hn y
  rw [← hy'] at hy
  have h1 : io e n (pj e n x) - x = io e n (pj e n (x - io e n y')) + (io e n y' - x) := by
    rw [map_sub, pj_io, map_sub]
    abel
  rw [dist_eq_norm, h1]
  refine (norm_add_le _ _).trans_lt ?_
  have h2 := norm_pj_le e n (x - io e n y')
  rw [norm_sub_rev] at h2
  rw [(io e n).norm_map]
  linarith

/-! ### The projections -/

/-- The projection of `E_n` that belongs to `a ∈ P_n`. -/
noncomputable def sp (R : GT Sig) (n : ℕ) (s : Bool) (a : R.P n) : (R.lv n).E →L[ℂ] (R.lv n).E :=
  selProj (R.lv n).lev s a

theorem norm_sp_le (n : ℕ) (s : Bool) (a : R.P n) (x : (R.lv n).E) : ‖sp R n s a x‖ ≤ ‖x‖ := norm_selProj_le _ _ _

theorem sp_idem (n : ℕ) (s : Bool) (a : R.P n) (x : (R.lv n).E) : sp R n s a (sp R n s a x) = sp R n s a x :=
  selProj_of_mem _ (selProj_mem _ _ _)

theorem inner_sp (n : ℕ) (s : Bool) (a : R.P n) (x y : (R.lv n).E) :
    inner ℂ (sp R n s a x) y = inner ℂ x (sp R n s a y) := inner_selProj _ s a x y

theorem norm_sq_sp (n : ℕ) (s : Bool) (a : R.P n) (x : (R.lv n).E) :
    ‖sp R n s a x‖ ^ 2 = (inner ℂ (sp R n s a x) x : ℂ).re := by
  rw [← sp_idem, inner_sp, inner_self_eq_norm_sq_to_K, sp_idem]
  norm_cast

theorem sp_bot (n : ℕ) (s : Bool) (x : (R.lv n).E) : sp R n s ⊥ x = 0 := by
  refine selProj_eq_zero _ fun g hg => ?_
  have h1 : g = 0 := by
    have h2 : (∑ p, (R.lv n).lev.pr p) g = g := by
      rw [(R.lv n).lev.sum_pr]
      rfl
    rw [← h2, sum_apply]
    exact Finset.sum_eq_zero fun p _ => hg p (not_sel_bot _ p)
  rw [h1, inner_zero_right]

theorem sp_top (n : ℕ) (s : Bool) (x : (R.lv n).E) : sp R n s ⊤ x = x :=
  selProj_of_mem _ fun p hp => absurd (sel_top s p) hp

/-- `S_n` leaves the range of `p_a` invariant. -/
theorem sp_S (n : ℕ) (s : Bool) (a : R.P n) (x : (R.lv n).E) :
    sp R n s a ((R.lv n).S (sp R n s a x)) = (R.lv n).S (sp R n s a x) := by
  refine selProj_of_mem _ fun p hp => ?_
  have h1 : (R.lv n).lev.pr p (sp R n s a x) = 0 := selProj_mem (R.lv n).lev a x p hp
  have h2 := DFunLike.congr_fun ((R.lv n).lev.pr_comm p) (sp R n s a x)
  change (R.lv n).S ((R.lv n).lev.pr p _) = (R.lv n).lev.pr p ((R.lv n).S _) at h2
  rw [← h2, h1, map_zero]

/-- The projection as an operator on `H`. -/
noncomputable def pp (n : ℕ) (a : R.P n) : H →L[ℂ] H := (io e n).toContinuousLinearMap ∘L sp R n (sgn n) a ∘L pj e n

theorem pp_apply (n : ℕ) (a : R.P n) (x : H) : pp e n a x = io e n (sp R n (sgn n) a (pj e n x)) := rfl

theorem norm_pp_le (n : ℕ) (a : R.P n) (x : H) : ‖pp e n a x‖ ≤ ‖x‖ := by
  rw [pp_apply, (io e n).norm_map]
  exact (norm_sp_le n _ _ _).trans (norm_pj_le e n x)

theorem inner_pp (n : ℕ) (a : R.P n) (x y : H) : inner ℂ (pp e n a x) y = inner ℂ x (pp e n a y) := by
  rw [pp_apply, pp_apply, ← inner_pj, inner_sp, inner_pj']

theorem pp_idem (n : ℕ) (a : R.P n) (x : H) : pp e n a (pp e n a x) = pp e n a x := by
  rw [pp_apply, pp_apply, pj_io, sp_idem]

end Limit

/-! ### The copies -/

section Cp

variable (R : GT Sig) (m : ℕ)

/-- The copies of the level `m` in the level `m + d`. -/
def GT.Cp : ℕ → Type
  | 0 => Unit
  | d + 1 => (Bool × R.A (m + d)) × GT.Cp d

noncomputable instance instFintypeCp : ∀ d, Fintype (GT.Cp R m d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d + 1 => by
    have := instFintypeCp d
    exact inferInstanceAs (Fintype ((Bool × R.A (m + d)) × GT.Cp R m d))

instance instNonemptyCp : ∀ d, Nonempty (GT.Cp R m d)
  | 0 => inferInstanceAs (Nonempty Unit)
  | d + 1 => by
    have := instNonemptyCp d
    exact inferInstanceAs (Nonempty ((Bool × R.A (m + d)) × GT.Cp R m d))

/-- The map of a copy. -/
def GT.cm : ∀ d, GT.Cp R m d → R.P (m + d) → R.P m
  | 0, _, s => s
  | d + 1, c, s => GT.cm d c.2 (R.φ (m + d) c.1.2 s)

theorem card_cp_pos (d : ℕ) : (0 : ℝ) < Fintype.card (GT.Cp R m d) := by exact_mod_cast Fintype.card_pos

theorem sum_cp {F : Type*} [AddCommMonoid F] (d : ℕ) (f : GT.Cp R m (d + 1) → F) :
    ∑ c, f c = ∑ i : Bool × R.A (m + d), ∑ c : GT.Cp R m d, f (i, c) :=
  Fintype.sum_prod_type (f : (Bool × R.A (m + d)) × GT.Cp R m d → F)

theorem card_cp (d : ℕ) : (Fintype.card (GT.Cp R m (d + 1)) : ℝ) =
    2 * Fintype.card (R.A (m + d)) * Fintype.card (GT.Cp R m d) := by
  have h1 := sum_cp R m d fun _ => (1 : ℝ)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_bool] at h1
  rw [h1]
  push_cast
  ring

end Cp

/-- A bound for each component. -/
theorem norm_toLp_le {ι : Type} [Fintype ι] {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {c : ℝ}
    (hc : 0 ≤ c) {f : ι → E} {g : ι → F} (h : ∀ i, ‖f i‖ ≤ c * ‖g i‖) :
    ‖(WithLp.toLp 2 f : PiLp 2 fun _ : ι => E)‖ ≤ c * ‖(WithLp.toLp 2 g : PiLp 2 fun _ : ι => F)‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

section Copies

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (R : GT Sig) (m : ℕ)

/-- The vector with given components in the copies. -/
noncomputable def jl : ∀ d, (GT.Cp R m d → (R.lv m).E) →ₗ[ℂ] (R.lv (m + d)).E
  | 0 => LinearMap.proj ()
  | d + 1 => (R.V (m + d)).toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℂ (Bool × R.A (m + d) → (R.lv (m + d)).E)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun i => jl d ∘ₗ LinearMap.funLeft ℂ (R.lv m).E fun c : GT.Cp R m d => (i, c)

theorem jl_zero (f : GT.Cp R m 0 → (R.lv m).E) : jl R m 0 f = f () := rfl

theorem jl_succ (d : ℕ) (f : GT.Cp R m (d + 1) → (R.lv m).E) :
    jl R m (d + 1) f = (R.V (m + d)) (WithLp.toLp 2 fun i => jl R m d fun c => f (i, c)) := rfl

theorem norm_sq_jl (d : ℕ) : ∀ f : GT.Cp R m d → (R.lv m).E, ‖jl R m d f‖ ^ 2 = ∑ c, ‖f c‖ ^ 2 := by
  induction d with
  | zero =>
    intro f
    rw [jl_zero]
    exact (Fintype.sum_unique (fun c : Unit => ‖f c‖ ^ 2)).symm
  | succ d ih =>
    intro f
    rw [jl_succ, (R.V (m + d)).norm_map, PiLp.norm_sq_eq_of_L2, sum_cp]
    exact Finset.sum_congr rfl fun i _ => ih fun c => f (i, c)

/-- The components have a common bound. -/
theorem norm_jl_le (d : ℕ) {f : GT.Cp R m d → (R.lv m).E} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ c, ‖f c‖ ≤ (√(Fintype.card (GT.Cp R m d)))⁻¹ * K) : ‖jl R m d f‖ ≤ K := by
  have hc := card_cp_pos R m d
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 ?_
  rw [norm_sq_jl]
  refine (Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (hf c) 2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hc.le,
    mul_inv_cancel_left₀ hc.ne']

variable {R}

/-- **One step** for families of vectors. -/
theorem fam_level (n : ℕ) (s : Bool) (z : R.P (n + 1))
    (f : PiLp 2 fun _ : Bool × R.A n => (R.lv n).E) :
    ‖sp R (n + 1) s z ((R.V n) f) -
      (R.V n) (WithLp.toLp 2 fun i => sp R n (sgn n) (R.φ n i.2 z) (f i))‖ ≤ 2 * R.lam n * ‖f‖ := by
  obtain ⟨⟨y, hy, h1⟩, y', hy', h2⟩ := R.fam n f z
  set x' := (R.V n) (WithLp.toLp 2 fun i => sp R n (sgn n) (R.φ n i.2 z) (f i)) with hx'
  set x'' := (R.V n) (WithLp.toLp 2 fun i => f i - sp R n (sgn n) (R.φ n i.2 z) (f i)) with hx''
  have h3 : (R.V n) f = x' + x'' := by
    rw [hx', hx'', ← map_add]
    exact congrArg _ (piLp_ext fun i => (add_sub_cancel _ _).symm)
  set Q := sp R (n + 1) s z with hQ
  have h5 : Q y = y := selProj_of_mem _ (lower_le_sel _ s z hy)
  have h6 : Q y' = 0 := selProj_eq_zero _ fun g hg => hy' g (sel_le_upper _ s z hg)
  have h7 : Q ((R.V n) f) - x' = Q (x'' - y') - ((x' - y) - Q (x' - y)) := by
    rw [h3, map_add, map_sub, map_sub, h5, h6]
    abel
  rw [h7]
  refine (norm_sub_le _ _).trans ?_
  have h8 : ‖Q (x'' - y')‖ ≤ R.lam n * ‖f‖ := (norm_selProj_le (s := s) (R.lv (n + 1)).lev z (x'' - y')).trans h2
  have h9 : ‖(x' - y) - Q (x' - y)‖ ≤ R.lam n * ‖f‖ :=
    (norm_sub_selProj_le (s := s) (R.lv (n + 1)).lev z (x' - y)).trans h1
  linarith

theorem sp_jl_aux (d : ℕ) : ∀ (s : R.P (m + d)) (f : GT.Cp R m d → (R.lv m).E),
    ‖sp R (m + d) (sgn (m + d)) s (jl R m d f) - jl R m d fun c => sp R m (sgn m) (GT.cm R m d c s) (f c)‖ ≤
      2 * (∑ i ∈ Finset.range d, R.lam (m + i)) * ‖jl R m d f‖ := by
  induction d with
  | zero =>
    intro s f
    rw [Finset.sum_range_zero, mul_zero, zero_mul]
    exact (norm_le_zero_iff.2 (sub_self _))
  | succ d ih =>
    intro s f
    obtain ⟨g, hg⟩ : ∃ g : PiLp 2 fun _ : Bool × R.A (m + d) => (R.lv (m + d)).E,
        g = WithLp.toLp 2 fun i => jl R m d fun c => f (i, c) := ⟨_, rfl⟩
    have h0 : jl R m (d + 1) f = (R.V (m + d)) g := by rw [hg, jl_succ]
    have h1 := fam_level (m + d) (sgn (m + d + 1)) s g
    have h2 : ‖(R.V (m + d)) (WithLp.toLp 2 fun i => sp R (m + d) (sgn (m + d)) (R.φ (m + d) i.2 s) (g i)) -
        jl R m (d + 1) fun c => sp R m (sgn m) (GT.cm R m (d + 1) c s) (f c)‖ ≤
        2 * (∑ i ∈ Finset.range d, R.lam (m + i)) * ‖g‖ := by
      rw [jl_succ, ← map_sub, (R.V (m + d)).norm_map]
      refine norm_toLp_le (f := fun i => sp R (m + d) (sgn (m + d)) (R.φ (m + d) i.2 s) (g i) -
        jl R m d fun c => sp R m (sgn m) (GT.cm R m (d + 1) (i, c) s) (f (i, c))) (g := fun i => g i)
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => (R.lam_pos _).le)) fun i => ?_
      rw [hg]
      exact ih (R.φ (m + d) i.2 s) fun c => f (i, c)
    have h3 : ‖(R.V (m + d)) g‖ = ‖g‖ := (R.V (m + d)).norm_map g
    rw [h0, h3, Finset.sum_range_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    ring

/-- **The projections and the copies.** -/
theorem sp_jl (d : ℕ) (s : R.P (m + d)) (f : GT.Cp R m d → (R.lv m).E) :
    ‖sp R (m + d) (sgn (m + d)) s (jl R m d f) - jl R m d fun c => sp R m (sgn m) (GT.cm R m d c s) (f c)‖ ≤
      4 * R.lam m * ‖jl R m d f‖ := by
  refine (sp_jl_aux m d s f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  linarith [sum_lam_le (R := R) m d]

variable (e : Emt R.tw H)

/-- **The diagonal copy.** -/
theorem io_jl (y : (R.lv m).E) (d : ℕ) : io e (m + d)
    (jl R m d fun _ => (((√(Fintype.card (GT.Cp R m d)) : ℝ) : ℂ)⁻¹) • y) = io e m y := by
  induction d with
  | zero =>
    have h1 : Fintype.card (GT.Cp R m 0) = 1 := Fintype.card_unit
    rw [jl_zero, h1, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, inv_one, one_smul]
    rfl
  | succ d ih =>
    rw [← ih, ← io_J e (m + d), jl_succ]
    refine congrArg _ (congrArg (R.V (m + d)) (piLp_ext fun i => ?_))
    have h1 : ((√(Fintype.card (GT.Cp R m (d + 1))) : ℝ) : ℂ)⁻¹ =
        ((√(Fintype.card (Bool × R.A (m + d))) : ℝ) : ℂ)⁻¹ *
          ((√(Fintype.card (GT.Cp R m d)) : ℝ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), card_cp, Fintype.card_prod,
        Fintype.card_bool]
      push_cast
      rfl
    change jl R m d (fun _ => _ • y) = _ • jl R m d fun _ => _ • y
    rw [← map_smul, h1]
    refine congrArg _ (funext fun c => ?_)
    exact mul_smul _ _ _

theorem inner_jl (d : ℕ) : ∀ f g : GT.Cp R m d → (R.lv m).E,
    inner ℂ (jl R m d f) (jl R m d g) = ∑ c, (inner ℂ (f c) (g c) : ℂ) := by
  induction d with
  | zero =>
    intro f g
    rw [jl_zero, jl_zero]
    exact (Fintype.sum_unique (fun c : Unit => (inner ℂ (f c) (g c) : ℂ))).symm
  | succ d ih =>
    intro f g
    rw [jl_succ, jl_succ, (R.V (m + d)).inner_map_map, PiLp.inner_apply, sum_cp]
    exact Finset.sum_congr rfl fun i _ => ih (fun c => f (i, c)) fun c => g (i, c)

/-- **The compression** of a projection of a later level. -/
theorem mean_near (d : ℕ) (a : R.P (m + d)) (x y : (R.lv m).E) :
    ‖inner ℂ (io e m y) (pp e (m + d) a (io e m x)) -
      ((Fintype.card (GT.Cp R m d) : ℝ) : ℂ)⁻¹ * ∑ c, inner ℂ y (sp R m (sgn m) (GT.cm R m d c a) x)‖ ≤
      4 * R.lam m * ‖x‖ * ‖y‖ := by
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = (((√(Fintype.card (GT.Cp R m d)) : ℝ) : ℂ)⁻¹) := ⟨_, rfl⟩
  have hc := card_cp_pos R m d
  have ht2 : (starRingEnd ℂ) t * t = ((Fintype.card (GT.Cp R m d) : ℝ) : ℂ)⁻¹ := by
    rw [ht, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
  have h1 : ∀ z : (R.lv m).E, io e m z = io e (m + d) (jl R m d fun _ => t • z) := fun z => by
    rw [ht]
    exact (io_jl m e z d).symm
  have h2 : ∀ z : (R.lv m).E, ‖jl R m d fun _ => t • z‖ = ‖z‖ := fun z => by
    rw [← (io e (m + d)).norm_map, ← h1, (io e m).norm_map]
  have h3 := sp_jl (R := R) m d a fun _ => t • x
  rw [h2] at h3
  rw [h1 x, h1 y, pp_apply, pj_io, (io e (m + d)).inner_map_map]
  have h4 : ((Fintype.card (GT.Cp R m d) : ℝ) : ℂ)⁻¹ * ∑ c, inner ℂ y (sp R m (sgn m) (GT.cm R m d c a) x) =
      inner ℂ (jl R m d fun _ => t • y) (jl R m d fun c => sp R m (sgn m) (GT.cm R m d c a) (t • x)) := by
    rw [inner_jl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ht2]
  rw [h4, ← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [h2, mul_comm]
  exact mul_le_mul_of_nonneg_right h3 (norm_nonneg y)

end Copies

/-! ### The exclusion -/

section Excl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : GT Sig} (e : Emt R.tw H)

/-- The two distances are not both small. -/
def Far (v w : H) (ε : ℝ) (n : ℕ) (a : R.P n) : Prop :=
  (∀ g ∈ bl (R.lv n).lev (Sel false a), ε ≤ ‖v - io e n g‖) ∨
    ∀ g, (∀ u ∈ bl (R.lv n).lev (Sel true a), inner ℂ g u = 0) → ε ≤ ‖w - io e n g‖

/-- The distance of a vector `v₀` near `v` from a vector of a space. -/
theorem far_aux {n : ℕ} {v : H} {v₀ : (R.lv n).E} {r l : ℝ} (hr : 0 < r) (hl : l ≤ r) (hv : ‖io e n v₀ - v‖ ≤ r / 4)
    {g : (R.lv (n + 1)).E} (hg : 4 * r ≤ ‖v - io e (n + 1) g‖) : √2 * r + l ≤ ‖R.J n v₀ - g‖ := by
  have h1 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h2 : ‖v - io e (n + 1) g‖ ≤ r / 4 + ‖R.J n v₀ - g‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (io e n v₀) _).trans (add_le_add ?_ (le_of_eq ?_))
    · rwa [norm_sub_rev]
    · rw [← io_J e n v₀, ← map_sub, (io e (n + 1)).norm_map]
  have h3 := mul_le_mul_of_nonneg_right h1 hr.le
  linarith

/-- **Step 1.** -/
theorem step_one {n : ℕ} (hn : Even n) {v w : H} {v₀ w₀ : (R.lv n).E} {r : ℝ} (hr : 0 < r) (hl : R.lam n ≤ r)
    (hv : ‖io e n v₀ - v‖ ≤ r / 4) (hw : ‖io e n w₀ - w‖ ≤ r / 4) (hvw : R.lam n * (‖v‖ + ‖w‖ + 2 * r) ≤ 1)
    (hfar : ∀ a, Far e v w (4 * r) (n + 1) a) : ∃ μ : ℝ, 0 < μ ∧ 4 * R.lam (n + 1) ≤ μ * R.lam n ^ 2 ∧
      ∀ x y : (R.lv (n + 1)).E, ∃ U ∈ (R.lv (n + 1)).lev.WW 2,
        μ ≤ (inner ℂ y (U x)).re + μ / r ^ 2 * (‖x - R.J n v₀‖ ^ 2 + ‖y - R.J n w₀‖ ^ 2) := by
  obtain ⟨μ, hμ, h1, h2⟩ := (R.test n) hn
  refine ⟨μ, hμ, h1, fun x y => ?_⟩
  by_cases h3 : r ^ 2 ≤ ‖x - R.J n v₀‖ ^ 2 + ‖y - R.J n w₀‖ ^ 2
  · refine ⟨0, IsLevel.zero_mem_WW _ 2, ?_⟩
    have h4 : μ / r ^ 2 * r ^ 2 = μ := div_mul_cancel₀ μ (by positivity)
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ μ / r ^ 2 by positivity)
    have h6 : (inner ℂ y ((0 : (R.lv (n + 1)).E →L[ℂ] (R.lv (n + 1)).E) x) : ℂ) = 0 := inner_zero_right y
    rw [h6, Complex.zero_re, zero_add]
    linarith
  push Not at h3
  have h4 : ‖x - R.J n v₀‖ ≤ r := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 ?_
    have := sq_nonneg ‖y - R.J n w₀‖
    linarith
  have h5 : ‖y - R.J n w₀‖ ≤ r := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 ?_
    have := sq_nonneg ‖x - R.J n v₀‖
    linarith
  have h6 : ∀ (z : H) (z₀ : (R.lv n).E) (x : (R.lv (n + 1)).E), ‖io e n z₀ - z‖ ≤ r / 4 → ‖x - R.J n z₀‖ ≤ r →
      ‖z‖ ≤ ‖v‖ + ‖w‖ → ‖x‖ ≤ 1 / R.lam n := fun z z₀ x hz hx hz' => by
    rw [le_div_iff₀ (R.lam_pos n), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (R.lam_pos n).le) hvw
    have h7 := norm_le_norm_add_norm_sub (R.J n z₀) x
    have h8 := norm_le_norm_add_norm_sub z (io e n z₀)
    rw [(R.J n).norm_map, norm_sub_rev] at h7
    rw [(io e n).norm_map, norm_sub_rev] at h8
    linarith
  obtain ⟨U, hU, h7⟩ := h2 r v₀ w₀ x y (h6 v v₀ x hv h4 (by have := norm_nonneg w; linarith))
    (h6 w w₀ y hw h5 (by have := norm_nonneg v; linarith)) h4 h5 fun a =>
      (hfar a).imp (fun h g hg => far_aux e hr hl hv (h g hg)) fun h g hg => far_aux e hr hl hw (h g hg)
  refine ⟨U, hU, h7.trans (le_add_of_nonneg_right (by positivity))⟩

/-- The inequality of Step 2 in `E_m`. -/
def Prp (R : GT Sig) (m : ℕ) (μ Λ s : ℝ) (v w x y : (R.lv m).E)
    (U : (R.lv m).E →L[ℂ] (R.lv m).E) : Prop :=
  μ ≤ (inner ℂ y (U x)).re + Λ * (‖x - v‖ ^ 2 + ‖y - w‖ ^ 2) + s * (‖x‖ ^ 2 + ‖y‖ ^ 2)

/-- **Step 2**, from `E_m` to `E_{m+1}`. -/
theorem step_up {m : ℕ} {μ Λ s : ℝ} (hΛ : 0 ≤ Λ) (hs : 0 ≤ s) {v w : (R.lv m).E}
    (h : ∀ x y, ∃ U ∈ (R.lv m).lev.WW 2, Prp R m μ Λ s v w x y U) (x y : (R.lv (m + 1)).E) :
    ∃ U ∈ (R.lv (m + 1)).lev.WW 2, (∃ q : ℂ[X], ‖e.hat (m + 1) U - aeval e.T q‖ ≤ 2 * R.lam m) ∧
      Prp R (m + 1) μ Λ (s + R.lam m) (R.J m v) (R.J m w) x y U := by
  choose U hU h1 using fun i : Bool × R.A m => h (lk (R.V m) x i) (lk (R.V m) y i)
  obtain ⟨q, -, hq1, hq2, hq3⟩ := R.cert' e m U hU
  refine ⟨_, hq1, ⟨q, hq3⟩, ?_⟩
  have h2 := mean_le h1 hΛ hs (add_le_add (norm_sq_lk_le (R.V m) x v) (norm_sq_lk_le (R.V m) y w))
    (add_le_add (norm_sq_lk_le' (R.V m) x) (norm_sq_lk_le' (R.V m) y))
  rw [← inner_cj_bd] at h2
  generalize aeval (R.lv (m + 1)).S q = A at hq2 ⊢
  generalize cj (R.V m) (bd U) = B at hq2 h2
  have h3 : (inner ℂ y (B x)).re ≤ (inner ℂ y (A x)).re + R.lam m * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have h4 : (inner ℂ y (A x)).re - (inner ℂ y (B x)).re = (inner ℂ y ((A - B) x)).re := by
      rw [_root_.sub_apply, inner_sub_right, Complex.sub_re]
    have h5 : ‖(inner ℂ y ((A - B) x) : ℂ)‖ ≤ ‖y‖ * (R.lam m / 2 * ‖x‖) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ hq2 x)
        (norm_nonneg y))
    have h6 := (abs_le.1 (Complex.abs_re_le_norm (inner ℂ y ((A - B) x)))).1
    have h7 : ‖y‖ * (R.lam m / 2 * ‖x‖) ≤ R.lam m * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have h8 := mul_nonneg (R.lam_pos m).le (sq_nonneg (‖x‖ - ‖y‖))
      have h9 := mul_nonneg (R.lam_pos m).le (add_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖))
      linarith
    linarith
  unfold Prp
  change μ ≤ (inner ℂ y (A x)).re +
    Λ * (‖x - (R.V m) (cp fun _ => v)‖ ^ 2 + ‖y - (R.V m) (cp fun _ => w)‖ ^ 2) + _
  linarith

/-- **Step 2.** -/
theorem iterate {n : ℕ} {μ Λ : ℝ} (hΛ : 0 ≤ Λ) {v w : (R.lv n).E}
    (h : ∀ x y, ∃ U ∈ (R.lv n).lev.WW 2, Prp R n μ Λ 0 v w x y U) {m : ℕ} (hm : n ≤ m) :
    ∃ v' w' : (R.lv m).E, io e m v' = io e n v ∧ io e m w' = io e n w ∧
      ∀ x y, ∃ U ∈ (R.lv m).lev.WW 2, Prp R m μ Λ (∑ j ∈ Finset.Ico n m, R.lam j) v' w' x y U := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty]
    exact ⟨v, w, rfl, rfl, h⟩
  | succ m hm ih =>
    obtain ⟨v', w', h1, h2, h3⟩ := ih
    refine ⟨R.J m v', R.J m w', (io_J e m v').trans h1, (io_J e m w').trans h2, fun x y => ?_⟩
    obtain ⟨U, hU, -, h4⟩ := step_up e hΛ (Finset.sum_nonneg fun j _ => (R.lam_pos j).le) h3 x y
    rw [Finset.sum_Ico_succ_top hm]
    exact ⟨U, hU, h4⟩

/-- The first term in the inequality for the projections of `v` and `w`. -/
theorem norm_inner_pj_le {v w : H} (hvw : ∀ q : ℂ[X], inner ℂ w (aeval e.T q v) = 0) {m : ℕ} {c : ℝ}
    {U : (R.lv m).E →L[ℂ] (R.lv m).E} (hU : ‖U‖ ≤ 1) (hq : ∃ q : ℂ[X], ‖e.hat m U - aeval e.T q‖ ≤ c) :
    ‖(inner ℂ (pj e m w) (U (pj e m v)) : ℂ)‖ ≤
      ‖io e m (pj e m w) - w‖ * ‖v‖ + ‖w‖ * ‖io e m (pj e m v) - v‖ + ‖w‖ * (c * ‖v‖) := by
  obtain ⟨q, hq⟩ := hq
  have h1 : (inner ℂ (pj e m w) (U (pj e m v)) : ℂ) = inner ℂ (io e m (pj e m w)) (e.hat m U (io e m (pj e m v))) := by
    have h2 : e.hat m U (io e m (pj e m v)) = io e m (U (pj e m v)) := e.hat_self m U _
    rw [h2, (io e m).inner_map_map]
  obtain ⟨A, hA⟩ : ∃ A, A = e.hat m U := ⟨_, rfl⟩
  have hA1 : ‖A‖ ≤ 1 := hA ▸ (e.norm_hat_le m U).trans hU
  have hA2 : ∀ x, ‖A x‖ ≤ ‖x‖ := fun x => by
    have h3 := A.le_of_opNorm_le hA1 x
    rwa [one_mul] at h3
  rw [← hA] at hq h1
  have h2 : (inner ℂ (pj e m w) (U (pj e m v)) : ℂ) = inner ℂ (io e m (pj e m w) - w) (A (io e m (pj e m v))) +
      inner ℂ w (A (io e m (pj e m v) - v)) + inner ℂ w ((A - aeval e.T q) v) := by
    rw [h1, _root_.sub_apply, inner_sub_right, hvw q, map_sub, inner_sub_right, inner_sub_left]
    ring
  rw [h2]
  have h3 : ‖io e m (pj e m v)‖ ≤ ‖v‖ := by
    rw [(io e m).norm_map]
    exact norm_pj_le e m v
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((hA2 _).trans h3) (norm_nonneg _))
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hA2 _) (norm_nonneg _))
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ hq v)
      (norm_nonneg _))

/-- Vectors of a common level with an even index near `v` and `w`. -/
theorem exists_even (v w : H) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) : ∃ n ≥ N, Even n ∧ ∃ v₀ w₀ : (R.lv n).E,
    ‖io e n v₀ - v‖ < δ ∧ ‖io e n w₀ - w‖ < δ := by
  obtain ⟨m₁, h1, v₁, hv⟩ := exists_near e v hδ N
  obtain ⟨m₂, h2, w₂, hw⟩ := exists_near e w hδ m₁
  obtain ⟨v₀, hv₀⟩ := exists_lift e (show m₁ ≤ 2 * m₂ by omega) v₁
  obtain ⟨w₀, hw₀⟩ := exists_lift e (show m₂ ≤ 2 * m₂ by omega) w₂
  exact ⟨2 * m₂, by omega, even_two_mul m₂, v₀, w₀, by rwa [hv₀], by rwa [hw₀]⟩

/-- **The exclusion.** If `w` is orthogonal to `q(T)v` for all polynomials `q`, then there are elements `a` of
arbitrarily late lattices for which both distances are small. -/
theorem exists_not_far {v w : H} (hvw : ∀ q : ℂ[X], inner ℂ w (aeval e.T q v) = 0) {ε : ℝ} (hε : 0 < ε) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∃ a, ¬ Far e v w ε n a := by
  by_contra hcon
  push Not at hcon
  have hfar : ∀ n ≥ n₀, ∀ a, Far e v w ε n a := hcon
  obtain ⟨r, hr, hεr⟩ : ∃ r : ℝ, 0 < r ∧ ε = 4 * r := ⟨ε / 4, by linarith, by ring⟩
  rw [hεr] at hfar
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ M = 2 * (‖v‖ + ‖w‖ + 2 * r) := ⟨_, by positivity, rfl⟩
  have h1 : ∀ᶠ n in atTop, R.lam n ≤ r ∧ R.lam n * M ≤ 1 := by
    have h2 := R.tendsto_lam.mul_const M
    rw [zero_mul] at h2
    exact (R.tendsto_lam.eventually_le_const hr).and (h2.eventually_le_const one_pos)
  obtain ⟨N, hN⟩ := h1.exists_forall_of_atTop
  obtain ⟨n, hn, hne, v₀, w₀, hv, hw⟩ := exists_even e v w (show 0 < r / 4 by linarith) (max N n₀)
  obtain ⟨hl, hlM⟩ := hN n ((le_max_left _ _).trans hn)
  have hl0 := R.lam_pos n
  have hlM' : R.lam n * (‖v‖ + ‖w‖ + 2 * r) ≤ 1 / 2 := by
    rw [hM] at hlM
    linarith
  obtain ⟨μ, hμ, hμ1, h2⟩ := step_one e hne hr hl hv.le hw.le (hlM'.trans (by norm_num)) fun a =>
    hfar (n + 1) (((le_max_right _ _).trans hn).trans (Nat.le_succ n)) a
  -- the limit of the first term
  have h3 : Tendsto (fun m => ‖io e (m + 1) (pj e (m + 1) w) - w‖ * ‖v‖ + ‖w‖ * ‖io e (m + 1) (pj e (m + 1) v) - v‖ +
      ‖w‖ * (2 * R.lam m * ‖v‖)) atTop (𝓝 (0 * ‖v‖ + ‖w‖ * 0 + ‖w‖ * (2 * 0 * ‖v‖))) := by
    have h4 : ∀ x : H, Tendsto (fun m => ‖io e (m + 1) (pj e (m + 1) x) - x‖) atTop (𝓝 0) := fun x =>
      (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_io_pj e x)).comp (tendsto_add_atTop_nat 1)
    exact (((h4 w).mul_const _).add ((h4 v).const_mul _)).add (((R.tendsto_lam.const_mul 2).mul_const _).const_mul _)
  have h3' : (0 : ℝ) * ‖v‖ + ‖w‖ * 0 + ‖w‖ * (2 * 0 * ‖v‖) = 0 := by ring
  rw [h3'] at h3
  obtain ⟨m, hm, hmn⟩ :=
    ((h3.eventually_lt_const (show 0 < μ / 2 by linarith)).and (eventually_ge_atTop (n + 1))).exists
  have hΛ : 0 ≤ μ / r ^ 2 := by positivity
  obtain ⟨v', w', hv', hw', h4⟩ := iterate e (n := n + 1) (v := R.J n v₀) (w := R.J n w₀) hΛ (fun x y => by
    obtain ⟨U, hU, h5⟩ := h2 x y
    refine ⟨U, hU, ?_⟩
    unfold Prp
    rwa [zero_mul, add_zero]) hmn
  obtain ⟨U, hU, hq, h5⟩ := step_up e hΛ (Finset.sum_nonneg fun j _ => (R.lam_pos j).le) h4 (pj e (m + 1) v)
    (pj e (m + 1) w)
  have h6 := norm_inner_pj_le e hvw hU.1 hq
  have h7 := (le_abs_self _).trans (Complex.abs_re_le_norm (inner ℂ (pj e (m + 1) w) (U (pj e (m + 1) v))))
  -- the second term
  have h8 : ∀ (z : H) (z₀ : (R.lv n).E) (z' : (R.lv m).E), io e m z' = io e (n + 1) (R.J n z₀) →
      ‖io e n z₀ - z‖ < r / 4 → ‖pj e (m + 1) z - R.J m z'‖ ^ 2 ≤ r ^ 2 / 16 := fun z z₀ z' h9 h10 => by
    have h11 : pj e (m + 1) z - R.J m z' = pj e (m + 1) (z - io e n z₀) := by
      rw [map_sub, ← io_J e n z₀, ← h9, ← io_J e m z', pj_io]
    rw [h11]
    have h12 := (norm_pj_le e (m + 1) (z - io e n z₀)).trans (norm_sub_rev z _ ▸ h10.le)
    refine (pow_le_pow_left₀ (norm_nonneg _) h12 2).trans (le_of_eq ?_)
    ring
  have h9 := mul_le_mul_of_nonneg_left (add_le_add (h8 v v₀ v' hv' hv) (h8 w w₀ w' hw' hw)) hΛ
  have h10 : μ / r ^ 2 * (r ^ 2 / 16 + r ^ 2 / 16) = μ / 8 := by
    field_simp
    norm_num
  -- the third term
  have h11 : ∑ j ∈ Finset.Ico (n + 1) m, R.lam j + R.lam m ≤ μ * R.lam n ^ 2 / 2 := by
    rw [← Finset.sum_Ico_succ_top hmn]
    have h12 := R.sum_lam_le (show n + 1 ≤ m + 1 by omega)
    have h13 := R.lam_pos (m + 1)
    linarith
  have h12 : ‖pj e (m + 1) v‖ ^ 2 + ‖pj e (m + 1) w‖ ^ 2 ≤ (‖v‖ + ‖w‖ + 2 * r) ^ 2 := by
    have h13 := pow_le_pow_left₀ (norm_nonneg _) (norm_pj_le e (m + 1) v) 2
    have h14 := pow_le_pow_left₀ (norm_nonneg _) (norm_pj_le e (m + 1) w) 2
    have h15 : 0 ≤ ‖v‖ := norm_nonneg v
    have h16 : 0 ≤ ‖w‖ := norm_nonneg w
    have h17 := mul_nonneg h15 h16
    have h18 := mul_nonneg (add_nonneg h15 h16) hr.le
    have h19 := sq_nonneg r
    linarith
  have h13 : (R.lam n * (‖v‖ + ‖w‖ + 2 * r)) ^ 2 ≤ 1 / 4 :=
    (pow_le_pow_left₀ (by positivity) hlM' 2).trans (by norm_num)
  have h14 : (∑ j ∈ Finset.Ico (n + 1) m, R.lam j + R.lam m) * (‖pj e (m + 1) v‖ ^ 2 + ‖pj e (m + 1) w‖ ^ 2) ≤
      μ / 8 := by
    refine (mul_le_mul h11 h12 (by positivity) (by positivity)).trans ?_
    have h15 := mul_le_mul_of_nonneg_left h13 hμ.le
    have h16 : μ * R.lam n ^ 2 / 2 * (‖v‖ + ‖w‖ + 2 * r) ^ 2 = μ * (R.lam n * (‖v‖ + ‖w‖ + 2 * r)) ^ 2 / 2 := by ring
    rw [h16]
    linarith
  unfold Prp at h5
  linarith

/-- **The cluster of elements.** -/
theorem exists_cluster {v w : H} (hvw : ∀ q : ℂ[X], inner ℂ w (aeval e.T q v) = 0) :
    ∃ (n : ℕ → ℕ) (a : ∀ k, R.P (n k)), (∀ k, k ≤ n k) ∧ Tendsto (fun k => pp e (n k) (a k) v) atTop (𝓝 v) ∧
      Tendsto (fun k => pp e (n k) (a k) w) atTop (𝓝 0) := by
  choose n hn a ha using fun k : ℕ => exists_not_far e hvw (Nat.one_div_pos_of_nat (α := ℝ) (n := k)) k
  have h0 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rwa [mul_zero] at h1
  have key : ∀ k, ‖pp e (n k) (a k) v - v‖ ≤ 2 * (1 / ((k : ℝ) + 1)) ∧
      ‖pp e (n k) (a k) w‖ ≤ 2 * (1 / ((k : ℝ) + 1)) := fun k => by
    have h1 := ha k
    unfold Far at h1
    push Not at h1
    obtain ⟨⟨g, hg, hg1⟩, g', hg', hg1'⟩ := h1
    have h3 := norm_pp_le e (n k) (a k) (v - io e (n k) g)
    have h4 := norm_pp_le e (n k) (a k) (w - io e (n k) g')
    have h5 : pp e (n k) (a k) (io e (n k) g) = io e (n k) g := by
      rw [pp_apply, pj_io]
      exact congrArg _ (selProj_of_mem _ (lower_le_sel _ _ _ hg))
    have h6 : pp e (n k) (a k) (io e (n k) g') = 0 := by
      rw [pp_apply, pj_io]
      exact (congrArg _ (selProj_eq_zero _ fun u hu => hg' u (sel_le_upper _ _ _ hu))).trans (map_zero _)
    rw [map_sub, h5] at h3
    rw [map_sub, h6, sub_zero] at h4
    constructor
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (io e (n k) g) _).trans ?_
      rw [norm_sub_rev (io e (n k) g)]
      linarith
    · linarith [norm_nonneg (w - io e (n k) g')]
  refine ⟨n, a, hn, ?_, squeeze_zero_norm (fun k => (key k).2) h0⟩
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _) (fun k => (key k).1) h0)

end Excl

end FinInv.Gen
