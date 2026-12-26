import FinInv.CompLatNext
import FinInv.Base0F

/-!
# The limit operator of a tower with many copies

`Tw Σ` is a sequence of finite-dimensional Hilbert spaces `E_n` with nilpotent contractions `S_n`, isometries `V_n` of
`E_n^{K_n}` into `E_{n+1}`, an orthonormal family `r_k` that spans the orthogonal complement of the range of `V_n`,
and numbers `ν_k ∈ Σ`, such that `S_{n+1}` is close to `Γ_n(S_n) + ∑_k ν_k r_k r_k*`. Here `Γ_n(G) = ∑_κ I_κ G I_κ*`
is `gm`, the operator `G` on all copies. The inclusion of `E_n` into `E_{n+1}` is `jm`: `x ↦ |K_n|^{-1/2} ∑_κ I_κ x`.
The numbers `λ_n` bound the errors. The levels of `stmt_next` (`FinInv/SpecCompLatStep.lean`) give such a tower; the
lattices do not occur here.

`Emt 𝒯 H` is a family of isometries `ι_n : E_n → H` that is compatible with the inclusions and has a dense union of
the ranges; `exists_emt`: it exists for `H = ℓ²`.

The statements and the proofs are those of `FinInv/ContLatLimit.lean`. There a vector is distributed over the first and
the last copy only; here it is distributed evenly over all copies. This is Subsection 5.2 and the part on the spectrum
in Section 7 of T. S. Tomar, "Compact lattices of invariant subspaces", version 3; the paper follows H. Liu and Q. Guo
and T. S. Tomar, "Continuous lattices of invariant subspaces", for the recursion and the limit; the computation of the
spectrum has its source in the draft "Spectra of transitive contractions and Halmos's third problem", which has no
author's name.

* `ch n G m`, `cht n G m`: the operators `Γ_{m-1} … Γ_n (G)` on `E_m`, without and with the diagonal parts.
* `Emt.hat n G`, `Emt.st n`: the operators on `H` defined by `ch n G` and by `cht n S_n`.
* `Emt.T`: the limit in norm of `st n`, with `‖T - st n‖ ≤ λ_n` and `‖T‖ ≤ 1`.
* `Emt.cert`: **Lemma 5.1**. If `q(0) = 0`, `|q|_1 ≤ C` and `|q| ≤ ε` on `Σ`, then `hat n (q(S_n))` is within
  `C λ_n + ε` of `q(T)`.
* `Emt.spectrum_eq`: `σ(T) = Σ`, if the numbers `ν_k` come close to every point of `Σ` at infinitely many levels.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial Filter Topology FinInv.Base0 ISP ISP.Base41

/-! ### One link -/

section Maps

variable {ι E E' : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'] (V : (PiLp 2 fun _ : ι => E) →ₗᵢ[ℂ] E')

/-- The operator `G` on all copies. -/
noncomputable def gm (G : E →L[ℂ] E) : E' →L[ℂ] E' := cj V (bd fun _ => G)

theorem gm_smul (a : ℂ) (G : E →L[ℂ] E) : gm V (a • G) = a • gm V G := cj_smul V a (bd fun _ => G)

theorem gm_sub (G G' : E →L[ℂ] E) : gm V (G - G') = gm V G - gm V G' :=
  cj_sub V (bd fun _ => G) (bd fun _ => G')

theorem gm_mul (G G' : E →L[ℂ] E) : gm V (G * G') = gm V G * gm V G' :=
  cj_mul V (bd fun _ => G) (bd fun _ => G')

theorem norm_gm_le (G : E →L[ℂ] E) : ‖gm V G‖ ≤ ‖G‖ :=
  (norm_cj_le V _).trans (norm_bd_le (norm_nonneg _) fun _ => le_rfl)

theorem aeval_bd (G : E →L[ℂ] E) (q : ℂ[X]) : aeval (bd fun _ : ι => G) q = bd fun _ => aeval G q := by
  have h1 : ∀ (k : ℕ) (x : PiLp 2 fun _ : ι => E) (i : ι), ((bd fun _ : ι => G) ^ k) x i = (G ^ k) (x i) := by
    intro k
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro x i
      rw [pow_succ_apply, bd_apply, ih, pow_succ_apply]
  refine ContinuousLinearMap.ext fun x => piLp_ext fun i => ?_
  rw [bd_apply, aeval_eq_sum_range, aeval_eq_sum_range, sum_apply, sum_apply, piLp_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change q.coeff k • ((bd fun _ : ι => G) ^ k) x i = q.coeff k • (G ^ k) (x i)
  rw [h1]

theorem norm_cp [Nonempty ι] (x : E) : ‖cp fun _ : ι => x‖ = ‖x‖ := by
  have hA : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have h1 : ∀ i : ι, ‖(cp fun _ : ι => x) i‖ ^ 2 = ‖x‖ ^ 2 / Fintype.card ι := fun i => by
    change ‖(((√(Fintype.card ι) : ℝ) : ℂ)⁻¹) • x‖ ^ 2 = _
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt hA.le, div_eq_inv_mul]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The inclusion `x ↦ |ι|^{-1/2} (x, …, x)`. -/
noncomputable def jm [Nonempty ι] : E →ₗᵢ[ℂ] E' where
  toFun x := V (cp fun _ => x)
  map_add' x y := by
    rw [← map_add]
    exact congrArg V (piLp_ext fun _ => smul_add _ x y)
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg V (piLp_ext fun _ => smul_comm _ c x)
  norm_map' x := (V.norm_map _).trans (norm_cp x)

variable [Nonempty ι]

theorem jm_apply (x : E) : jm V x = V (cp fun _ => x) := rfl

theorem gm_jm (G : E →L[ℂ] E) (x : E) : gm V G (jm V x) = jm V (G x) := by
  rw [gm, jm_apply, jm_apply, cj_apply_map]
  exact congrArg V (piLp_ext fun _ => map_smul G _ x)

theorem inner_jm (u : E) (y : E') :
    inner ℂ (jm V u) y = ∑ i, ((√(Fintype.card ι) : ℝ) : ℂ)⁻¹ * inner ℂ u (iadj V y i) := by
  rw [jm_apply, ← inner_iadj, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change inner ℂ ((((√(Fintype.card ι) : ℝ) : ℂ)⁻¹) • u) _ = _
  rw [inner_smul_left, map_inv₀, Complex.conj_ofReal]

theorem inner_jm_gm_eq {G : E →L[ℂ] E} {u : E} {z : ℂ} (hu : ∀ y, inner ℂ u (G y) = z * inner ℂ u y) (y : E') :
    inner ℂ (jm V u) (gm V G y) = z * inner ℂ (jm V u) y := by
  rw [inner_jm, inner_jm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gm, cj_apply, iadj_apply, bd_apply, hu]
  ring

omit [Nonempty ι] in
theorem inner_gm_of_iadj {g : E'} (hg : iadj V g = 0) (G : E →L[ℂ] E) (y : E') : inner ℂ g (gm V G y) = 0 := by
  rw [gm, cj_apply, ← inner_conj_symm, ← inner_iadj, hg, inner_zero_right, map_zero]

end Maps

/-! ### Towers -/

variable {Sig : Set ℂ}

/-- A tower. -/
structure Tw (Sig : Set ℂ) where
  /-- The spaces. -/
  E : ℕ → Type
  [grp : ∀ n, NormedAddCommGroup (E n)]
  [inn : ∀ n, InnerProductSpace ℂ (E n)]
  [fin : ∀ n, FiniteDimensional ℂ (E n)]
  /-- The operators. -/
  S : ∀ n, E n →L[ℂ] E n
  /-- The orders of nilpotency. -/
  d : ℕ → ℕ
  d_pos : ∀ n, 0 < d n
  pw : ∀ n, S n ^ d n = 0
  nS : ∀ n, ‖S n‖ ≤ 1
  /-- The index sets of the copies. -/
  K : ℕ → Type
  [fK : ∀ n, Fintype (K n)]
  [nK : ∀ n, Nonempty (K n)]
  /-- The isometries. -/
  V : ∀ n, (PiLp 2 fun _ : K n => E n) →ₗᵢ[ℂ] E (n + 1)
  /-- The index sets of the diagonal parts. -/
  κ : ℕ → Type
  [fκ : ∀ n, Fintype (κ n)]
  /-- The vectors of the diagonal parts. -/
  r : ∀ n, κ n → E (n + 1)
  /-- The entries of the diagonal parts. -/
  ν : ∀ n, κ n → ℂ
  ortho : ∀ n, Orthonormal ℂ (r n)
  range : ∀ n k, iadj (V n) (r n k) = 0
  full : ∀ n, Full (V n) (r n)
  mem : ∀ n k, ν n k ∈ Sig
  /-- The numbers `λ_n`. -/
  lam : ℕ → ℝ
  lam_pos : ∀ n, 0 < lam n
  lam_zero_le : lam 0 ≤ 1
  half : ∀ n, lam (n + 1) ≤ lam n / 2
  near : ∀ n, ‖S (n + 1) - (gm (V n) (S n) + dgo (r n) (ν n))‖ ≤ lam n / 2
  small : ∀ n, 2 * (d n : ℝ) * lam n ≤ (((n : ℝ) + 1) ^ d n)⁻¹
  disc : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8

attribute [instance] Tw.grp Tw.inn Tw.fin Tw.fK Tw.nK Tw.fκ

/-- The inclusion of `E_n` into `E_{n+1}`. -/
noncomputable def Tw.J (𝒯 : Tw Sig) (n : ℕ) : 𝒯.E n →ₗᵢ[ℂ] 𝒯.E (n + 1) := jm (𝒯.V n)

theorem Tw.lam_le_pow (𝒯 : Tw Sig) (n : ℕ) : 𝒯.lam n ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simpa using 𝒯.lam_zero_le
  | succ n ih =>
    have := 𝒯.half n
    rw [pow_succ]
    linarith

/-- Compatible isometries into `H` with dense union of the ranges. -/
structure Emt (𝒯 : Tw Sig) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The isometries. -/
  ι : ∀ n, 𝒯.E n →ₗᵢ[ℂ] H
  ι_J : ∀ n x, ι (n + 1) (𝒯.J n x) = ι n x
  dense : ∀ (x : H) (ε : ℝ), 0 < ε → ∃ n, ∀ m ≥ n, ∃ y, ‖ι m y - x‖ < ε

/-! ### The operators on the later levels -/

section Chain

variable (𝒯 : Tw Sig)

/-- `Γ_{m-1} … Γ_n (G)`. -/
noncomputable def ch (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (m : ℕ) (h : n ≤ m) :
    𝒯.E m →L[ℂ] 𝒯.E m :=
  Nat.leRec (motive := fun m _ => 𝒯.E m →L[ℂ] 𝒯.E m) G (fun k _ g => gm (𝒯.V k) g) h

theorem ch_self (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) : ch 𝒯 n G n le_rfl = G := Nat.leRec_self _ _

theorem ch_succ (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (m : ℕ) (h : n ≤ m) :
    ch 𝒯 n G (m + 1) (h.trans (Nat.le_succ m)) = gm (𝒯.V m) (ch 𝒯 n G m h) := Nat.leRec_succ _ _ h

theorem ch_J (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (m : ℕ) (h : n ≤ m) (x : 𝒯.E m) :
    ch 𝒯 n G (m + 1) (h.trans (Nat.le_succ m)) (𝒯.J m x) = 𝒯.J m (ch 𝒯 n G m h x) := by
  rw [ch_succ]
  exact gm_jm _ _ _

theorem norm_ch_le (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (m : ℕ) (h : n ≤ m) : ‖ch 𝒯 n G m h‖ ≤ ‖G‖ := by
  induction m, h using Nat.le_induction with
  | base => rw [ch_self]
  | succ m h ih => rw [ch_succ (h := h)]; exact (norm_gm_le _ _).trans ih

/-- The diagonal part of the link `n`. -/
noncomputable def Tw.Nd (n : ℕ) : 𝒯.E (n + 1) →L[ℂ] 𝒯.E (n + 1) := dgo (𝒯.r n) (𝒯.ν n)

/-- `Γ_n(G) + N_n`, applied repeatedly. -/
noncomputable def cht (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (m : ℕ) (h : n ≤ m) :
    𝒯.E m →L[ℂ] 𝒯.E m :=
  Nat.leRec (motive := fun m _ => 𝒯.E m →L[ℂ] 𝒯.E m) G (fun k _ g => gm (𝒯.V k) g + 𝒯.Nd k) h

theorem cht_self (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) : cht 𝒯 n G n le_rfl = G := Nat.leRec_self _ _

theorem cht_succ (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (m : ℕ) (h : n ≤ m) :
    cht 𝒯 n G (m + 1) (h.trans (Nat.le_succ m)) = gm (𝒯.V m) (cht 𝒯 n G m h) + 𝒯.Nd m := Nat.leRec_succ _ _ h

theorem Tw.dgo_J (n : ℕ) (μ : (𝒯.κ n) → ℂ) (x : 𝒯.E n) : dgo (𝒯.r n) μ (𝒯.J n x) = 0 :=
  dgo_eq_zero _ _ fun k => inner_V_r (𝒯.range n) k _

theorem cht_J (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (m : ℕ) (h : n ≤ m) (x : 𝒯.E m) :
    cht 𝒯 n G (m + 1) (h.trans (Nat.le_succ m)) (𝒯.J m x) = 𝒯.J m (cht 𝒯 n G m h x) := by
  rw [cht_succ, add_apply, Tw.Nd, 𝒯.dgo_J, add_zero]
  exact gm_jm _ _ _

/-- The norm of `Γ_n(G)` plus a diagonal operator is at most the maximum of the norms. -/
theorem Tw.norm_gm_add_le (n : ℕ) {G : 𝒯.E n →L[ℂ] 𝒯.E n} {μ : (𝒯.κ n) → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hG : ‖G‖ ≤ c) (hμ : ∀ k, ‖μ k‖ ≤ c) : ‖gm (𝒯.V n) G + dgo (𝒯.r n) μ‖ ≤ c :=
  norm_cj_add_dgo_le (𝒯.ortho n) (𝒯.range n) hc ((norm_bd_le (norm_nonneg _) fun _ => le_rfl).trans hG) hμ

theorem norm_cht_le (n : ℕ) {G : 𝒯.E n →L[ℂ] 𝒯.E n} (hG : ‖G‖ ≤ 1) (m : ℕ) (h : n ≤ m) :
    ‖cht 𝒯 n G m h‖ ≤ 1 := by
  induction m, h using Nat.le_induction with
  | base => rwa [cht_self]
  | succ m h ih =>
    rw [cht_succ (h := h)]
    exact 𝒯.norm_gm_add_le m zero_le_one ih fun k => (𝒯.disc _ ((𝒯.mem m) k)).trans (by norm_num)

theorem cht_sub (n : ℕ) (G G' : 𝒯.E n →L[ℂ] 𝒯.E n) (m : ℕ) (h : n ≤ m) :
    cht 𝒯 n G m h - cht 𝒯 n G' m h = ch 𝒯 n (G - G') m h := by
  induction m, h using Nat.le_induction with
  | base => rw [cht_self, cht_self, ch_self]
  | succ m h ih =>
    rw [cht_succ (h := h), cht_succ (h := h), ch_succ (h := h), ← ih, add_sub_add_right_eq_sub]
    exact (gm_sub _ _ _).symm

theorem cht_left (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (m : ℕ) (h : n + 1 ≤ m) :
    cht 𝒯 (n + 1) (gm (𝒯.V n) G + 𝒯.Nd n) m h = cht 𝒯 n G m ((Nat.le_succ n).trans h) := by
  induction m, h using Nat.le_induction with
  | base =>
    have h1 := cht_succ 𝒯 n G n le_rfl
    rw [cht_self] at h1
    rw [cht_self]
    exact h1.symm
  | succ m h ih =>
    have h1 := cht_succ 𝒯 n G m ((Nat.le_succ n).trans h)
    rw [cht_succ (h := h), ih]
    exact h1.symm

end Chain

/-! ### The operators on `H` -/

section Limit

variable {𝒯 : Tw Sig} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emt 𝒯 H)

/-- What holds on all `ι_m (E_m)`, `m ≥ n`, and is closed holds on `H`. -/
theorem Emt.closed_induction {p : H → Prop} (hp : IsClosed {x | p x}) (n : ℕ) (h : ∀ m ≥ n, ∀ y, p (e.ι m y)) (x : H) :
    p x := by
  have h1 : x ∈ closure {x | p x} := Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨k, hk⟩ := e.dense x ε hε
    obtain ⟨y, hy⟩ := hk (max n k) (le_max_right _ _)
    refine ⟨e.ι _ y, h _ (le_max_left _ _) y, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact hy
  rwa [hp.closure_eq] at h1

theorem Emt.ext {A B : H →L[ℂ] H} (n : ℕ) (h : ∀ m ≥ n, ∀ y, A (e.ι m y) = B (e.ι m y)) : A = B :=
  ContinuousLinearMap.ext fun x => e.closed_induction (isClosed_eq A.continuous B.continuous) n h x

/-- The adjoint of `ι_n`. -/
noncomputable def Emt.P (n : ℕ) : H →L[ℂ] 𝒯.E n := ContinuousLinearMap.adjoint (e.ι n).toContinuousLinearMap

theorem Emt.inner_P (n : ℕ) (x : 𝒯.E n) (y : H) : inner ℂ x (e.P n y) = inner ℂ (e.ι n x) y :=
  ContinuousLinearMap.adjoint_inner_right (e.ι n).toContinuousLinearMap x y

theorem Emt.P_ι (n : ℕ) (x : 𝒯.E n) : e.P n (e.ι n x) = x := by
  refine ext_inner_left ℂ fun y => ?_
  rw [e.inner_P, (e.ι n).inner_map_map]

theorem Emt.norm_P_le (n : ℕ) (y : H) : ‖e.P n y‖ ≤ ‖y‖ := by
  have h1 : ‖e.P n‖ ≤ 1 := by
    rw [Emt.P, LinearIsometryEquiv.norm_map]
    exact (e.ι n).norm_toContinuousLinearMap_le
  exact ((e.P n).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) h1)

/-- A family of operators on the levels `m ≥ n` that is compatible with the isometries `J_m`. -/
def Compat (𝒯 : Tw Sig) (n : ℕ) (g : ∀ m, n ≤ m → 𝒯.E m →L[ℂ] 𝒯.E m) : Prop :=
  ∀ m (h : n ≤ m) x, g (m + 1) (h.trans (Nat.le_succ m)) (𝒯.J m x) = 𝒯.J m (g m h x)

theorem Emt.exists_up {n k m : ℕ} {g : ∀ m, n ≤ m → 𝒯.E m →L[ℂ] 𝒯.E m} (hg : Compat 𝒯 n g)
    (hk : n ≤ k)
    (h : k ≤ m) (x : 𝒯.E k) : ∃ x' : 𝒯.E m, e.ι m x' = e.ι k x ∧
      e.ι m (g m (hk.trans h) x') = e.ι k (g k hk x) := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨x, rfl, rfl⟩
  | succ m h ih =>
    obtain ⟨x', h1, h2⟩ := ih
    refine ⟨𝒯.J m x', (e.ι_J m x').trans h1, ?_⟩
    have h3 := hg m (hk.trans h) x'
    rw [h3, e.ι_J]
    exact h2

/-- A bounded compatible family of operators defines an operator on `H`. -/
theorem Emt.exists_lim {n : ℕ} {g : ∀ m, n ≤ m → 𝒯.E m →L[ℂ] 𝒯.E m} (hg : Compat 𝒯 n g) {b : ℝ}
    (hb : 0 ≤ b)
    (hgb : ∀ m h, ‖g m h‖ ≤ b) : ∃ A : H →L[ℂ] H, ‖A‖ ≤ b ∧
      ∀ (m : ℕ) (h : n ≤ m) (x : 𝒯.E m), A (e.ι m x) = e.ι m (g m h x) := by
  let f : ℕ → H →L[ℂ] H := fun k =>
    (e.ι (n + k)).toContinuousLinearMap ∘L g (n + k) (Nat.le_add_right n k) ∘L e.P (n + k)
  have hfa : ∀ k x, f k x = e.ι (n + k) (g (n + k) (Nat.le_add_right n k) (e.P (n + k) x)) := fun _ _ => rfl
  have hfn : ∀ k x, ‖f k x‖ ≤ b * ‖x‖ := fun k x => by
    rw [hfa, (e.ι _).norm_map]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (hgb _ _) (e.norm_P_le _ x) (norm_nonneg _) hb
  have hfe : ∀ (m : ℕ) (h : n ≤ m) (x : 𝒯.E m) (k : ℕ), m ≤ n + k → f k (e.ι m x) = e.ι m (g m h x) := by
    intro m h x k hk
    obtain ⟨x', h1, h2⟩ := e.exists_up hg h hk x
    rw [hfa, ← h1, e.P_ι]
    exact h2
  have hfc : ∀ x, CauchySeq fun k => f k x := fun x => by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    have hc : (0 : ℝ) < 2 * (b + 1) := by positivity
    obtain ⟨m₀, hm₀⟩ := e.dense x (ε / (2 * (b + 1))) (div_pos hε hc)
    obtain ⟨y, hy⟩ := hm₀ (max n m₀) (le_max_right _ _)
    refine ⟨max n m₀, fun k hk => ?_⟩
    have h1 := hfe _ (le_max_left n m₀) y k (hk.le.trans (Nat.le_add_left _ _))
    have h2 := hfe _ (le_max_left n m₀) y (max n m₀) (Nat.le_add_left _ _)
    have h3 : f k x - f (max n m₀) x = f k (x - e.ι _ y) - f (max n m₀) (x - e.ι _ y) := by
      rw [map_sub, map_sub, h1, h2]
      abel
    rw [dist_eq_norm, h3]
    have h4 : ‖x - e.ι _ y‖ < ε / (2 * (b + 1)) := by rwa [norm_sub_rev]
    rw [lt_div_iff₀ hc] at h4
    calc ‖f k (x - e.ι _ y) - f (max n m₀) (x - e.ι _ y)‖ ≤ b * ‖x - e.ι _ y‖ + b * ‖x - e.ι _ y‖ :=
          (norm_sub_le _ _).trans (add_le_add (hfn _ _) (hfn _ _))
      _ < ε := by nlinarith [norm_nonneg (x - e.ι _ y)]
  choose a ha using fun x => cauchySeq_tendsto_of_complete (hfc x)
  let A₀ : H →ₗ[ℂ] H :=
    { toFun := a
      map_add' := fun x y => tendsto_nhds_unique (ha (x + y)) (by simpa only [map_add] using (ha x).add (ha y))
      map_smul' := fun s x => tendsto_nhds_unique (ha (s • x)) (by
        simpa only [map_smul, RingHom.id_apply] using (ha x).const_smul s) }
  have hA : ∀ x, ‖A₀ x‖ ≤ b * ‖x‖ := fun x =>
    le_of_tendsto (ha x).norm (Eventually.of_forall fun k => hfn k x)
  refine ⟨A₀.mkContinuous b hA, LinearMap.mkContinuous_norm_le _ hb _, fun m h x => ?_⟩
  refine tendsto_nhds_unique (ha (e.ι m x)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop m] with k hk
  exact (hfe m h x k (hk.trans (Nat.le_add_left _ _))).symm

theorem Emt.exists_hat (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) : ∃ A : H →L[ℂ] H, ‖A‖ ≤ ‖G‖ ∧
    ∀ (m : ℕ) (h : n ≤ m) (x : 𝒯.E m), A (e.ι m x) = e.ι m (ch 𝒯 n G m h x) :=
  e.exists_lim (g := ch 𝒯 n G) (fun m h x => ch_J 𝒯 n G m h x) (norm_nonneg _) fun m h => norm_ch_le 𝒯 n G m h

/-- The operator on `H` defined by an operator `G` on `E_n`. -/
noncomputable def Emt.hat (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) : H →L[ℂ] H :=
  Classical.choose (e.exists_hat n G)

theorem Emt.norm_hat_le (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) : ‖e.hat n G‖ ≤ ‖G‖ :=
  (Classical.choose_spec (e.exists_hat n G)).1

theorem Emt.hat_ι (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (m : ℕ) (h : n ≤ m) (x : 𝒯.E m) :
    e.hat n G (e.ι m x) = e.ι m (ch 𝒯 n G m h x) := (Classical.choose_spec (e.exists_hat n G)).2 m h x

theorem Emt.hat_self (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (x : 𝒯.E n) :
    e.hat n G (e.ι n x) = e.ι n (G x) := by
  rw [e.hat_ι n G n le_rfl, ch_self]

/-! ### The approximating operators and their limit -/

theorem Emt.exists_st (n : ℕ) : ∃ A : H →L[ℂ] H, ‖A‖ ≤ 1 ∧
    ∀ (m : ℕ) (h : n ≤ m) (x : 𝒯.E m), A (e.ι m x) = e.ι m (cht 𝒯 n (𝒯.S n) m h x) :=
  e.exists_lim (g := cht 𝒯 n (𝒯.S n)) (fun m h x => cht_J 𝒯 n _ m h x) zero_le_one fun m h =>
    norm_cht_le 𝒯 n (𝒯.nS n) m h

/-- The operator on `H` that extends `S_n` with the diagonal parts of the later links. -/
noncomputable def Emt.st (n : ℕ) : H →L[ℂ] H := Classical.choose (e.exists_st n)

theorem Emt.norm_st_le (n : ℕ) : ‖e.st n‖ ≤ 1 := (Classical.choose_spec (e.exists_st n)).1

theorem Emt.st_ι (n : ℕ) (m : ℕ) (h : n ≤ m) (x : 𝒯.E m) :
    e.st n (e.ι m x) = e.ι m (cht 𝒯 n (𝒯.S n) m h x) := (Classical.choose_spec (e.exists_st n)).2 m h x

theorem Emt.st_self (n : ℕ) (x : 𝒯.E n) : e.st n (e.ι n x) = e.ι n ((𝒯.S n) x) := by
  rw [e.st_ι n n le_rfl, cht_self]

theorem Emt.st_succ_sub (n : ℕ) : e.st (n + 1) - e.st n =
    e.hat (n + 1) ((𝒯.S (n + 1)) - (gm (𝒯.V n) (𝒯.S n) + 𝒯.Nd n)) :=
  e.ext (n + 1) fun m hm y => by
    rw [sub_apply, e.st_ι (n + 1) m hm, e.st_ι n m ((Nat.le_succ n).trans hm), e.hat_ι (n + 1) _ m hm, ← cht_sub,
      cht_left, sub_apply, map_sub]

theorem Emt.norm_st_succ_sub_le (n : ℕ) : ‖e.st (n + 1) - e.st n‖ ≤ 𝒯.lam n - 𝒯.lam (n + 1) := by
  rw [e.st_succ_sub]
  refine ((e.norm_hat_le _ _).trans (𝒯.near n)).trans ?_
  have := (𝒯.half n)
  linarith

theorem Emt.norm_st_sub_le {n m : ℕ} (h : n ≤ m) : ‖e.st m - e.st n‖ ≤ 𝒯.lam n - 𝒯.lam m := by
  induction m, h using Nat.le_induction with
  | base => rw [sub_self, norm_zero, sub_self]
  | succ m h ih =>
    have h1 := e.norm_st_succ_sub_le m
    have h2 := norm_add_le (e.st (m + 1) - e.st m) (e.st m - e.st n)
    rw [sub_add_sub_cancel] at h2
    linarith

theorem Emt.exists_T : ∃ T : H →L[ℂ] H, Tendsto e.st atTop (𝓝 T) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun n => ?_)
  rw [dist_comm, dist_eq_norm, one_mul]
  have h1 := e.norm_st_succ_sub_le n
  have h2 := 𝒯.lam_pos (n + 1)
  have h3 := 𝒯.lam_le_pow n
  linarith

/-- The limit operator. -/
noncomputable def Emt.T : H →L[ℂ] H := Classical.choose e.exists_T

theorem Emt.tendsto_T : Tendsto e.st atTop (𝓝 e.T) := Classical.choose_spec e.exists_T

theorem Emt.norm_T_sub_le (n : ℕ) : ‖e.T - e.st n‖ ≤ 𝒯.lam n := by
  refine le_of_tendsto (e.tendsto_T.sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  have h1 := e.norm_st_sub_le hm
  have h2 := 𝒯.lam_pos m
  linarith

theorem Emt.norm_T_le : ‖e.T‖ ≤ 1 := le_of_tendsto e.tendsto_T.norm (Eventually.of_forall fun n => e.norm_st_le n)

/-! ### Polynomials in the limit operator -/

/-- A polynomial without constant term acts on `Γ_n(G) + N_n` part by part. -/
theorem Tw.aeval_gm (𝒯 : Tw Sig) (n : ℕ) (G : 𝒯.E n →L[ℂ] 𝒯.E n) {q : ℂ[X]}
    (hq : q.coeff 0 = 0) :
    aeval (gm (𝒯.V n) G + 𝒯.Nd n) q =
      gm (𝒯.V n) (aeval G q) + dgo (𝒯.r n) fun k => q.eval ((𝒯.ν n) k) := by
  rw [Tw.Nd, aeval_add_dgo (𝒯.ortho n)
    (fun k => by rw [gm, cj_apply, (𝒯.range n) k, map_zero, map_zero])
    (fun k x => by rw [gm, cj_apply]; exact inner_V_r (𝒯.range n) k _) _ hq, gm, aeval_cj _ _ hq, aeval_bd]
  rfl

theorem Emt.aeval_st_ι (n m : ℕ) (h : n ≤ m) (q : ℂ[X]) (x : 𝒯.E m) :
    aeval (e.st n) q (e.ι m x) = e.ι m (aeval (cht 𝒯 n (𝒯.S n) m h) q x) := by
  have hpow : ∀ k : ℕ, (e.st n ^ k) (e.ι m x) = e.ι m ((cht 𝒯 n (𝒯.S n) m h ^ k) x) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ_apply, ih, e.st_ι n m h, pow_succ_apply]
  rw [aeval_eq_sum_range, aeval_eq_sum_range, sum_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_apply, smul_apply, map_smul, hpow]

theorem Emt.norm_aeval_st_sub_le (n : ℕ) {q : ℂ[X]} (hq : q.coeff 0 = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) : ‖aeval (e.st n) q - e.hat n (aeval (𝒯.S n) q)‖ ≤ ε := by
  have key : ∀ m (h : n ≤ m), ‖aeval (cht 𝒯 n (𝒯.S n) m h) q - ch 𝒯 n (aeval (𝒯.S n) q) m h‖ ≤ ε := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => rwa [cht_self, ch_self, sub_self, norm_zero]
    | succ m h ih =>
      have e1 : aeval (cht 𝒯 n (𝒯.S n) (m + 1) (h.trans (Nat.le_succ m))) q -
          ch 𝒯 n (aeval (𝒯.S n) q) (m + 1) (h.trans (Nat.le_succ m)) =
          gm (𝒯.V m) (aeval (cht 𝒯 n (𝒯.S n) m h) q - ch 𝒯 n (aeval (𝒯.S n) q) m h) +
            dgo (𝒯.r m) fun k => q.eval ((𝒯.ν m) k) := by
        rw [cht_succ (h := h), ch_succ (h := h), 𝒯.aeval_gm m _ hq, gm_sub]
        abel
      have h2 := 𝒯.norm_gm_add_le m hε ih fun k => hS _ ((𝒯.mem m) k)
      rw [← e1] at h2
      exact h2
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x => ?_
  refine e.closed_induction (p := fun x => ‖(aeval (e.st n) q - e.hat n (aeval (𝒯.S n) q)) x‖ ≤ ε * ‖x‖)
    (isClosed_le (ContinuousLinearMap.continuous _).norm (continuous_const.mul continuous_norm)) n
    (fun m hm y => ?_) x
  rw [sub_apply, e.aeval_st_ι n m hm, e.hat_ι n _ m hm, ← map_sub, (e.ι m).norm_map, (e.ι m).norm_map, ← sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (key m hm) (norm_nonneg _))

theorem Emt.cert (n : ℕ) {q : ℂ[X]} (hq : q.coeff 0 = 0) {C : ℝ} (hC : wt q ≤ C) {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) : ‖e.hat n (aeval (𝒯.S n) q) - aeval e.T q‖ ≤ C * 𝒯.lam n + ε := by
  have h0 : ‖e.st n - e.T‖ ≤ 𝒯.lam n := by
    rw [norm_sub_rev]
    exact e.norm_T_sub_le n
  have h1 := (price (e.norm_st_le n) e.norm_T_le q).trans
    (mul_le_mul hC h0 (norm_nonneg _) ((wt_nonneg q).trans hC))
  have h2 := e.norm_aeval_st_sub_le n hq hε hS
  have h3 : e.hat n (aeval (𝒯.S n) q) - aeval e.T q =
      (aeval (e.st n) q - aeval e.T q) - (aeval (e.st n) q - e.hat n (aeval (𝒯.S n) q)) := by abel
  rw [h3]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-! ### Vectors orthogonal to the range of `G - z` -/

/-- If `⟨u, (S_{n+1})₀ y⟩ = z ⟨u, y⟩` for the operator `(S_{n+1})₀ = Γ_n(S_n) + N_n`, the same holds for `st n`. -/
theorem Emt.inner_st (n : ℕ) {z : ℂ} {u : 𝒯.E (n + 1)}
    (hu : ∀ y, inner ℂ u ((gm (𝒯.V n) (𝒯.S n) + 𝒯.Nd n) y) = z * inner ℂ u y) (x : H) :
    inner ℂ (e.ι (n + 1) u) (e.st n x) = z * inner ℂ (e.ι (n + 1) u) x := by
  set G := gm (𝒯.V n) (𝒯.S n) + 𝒯.Nd n with hG
  have key : ∀ m (h : n + 1 ≤ m), ∃ u' : 𝒯.E m, e.ι m u' = e.ι (n + 1) u ∧
      ∀ y, inner ℂ u' (cht 𝒯 (n + 1) G m h y) = z * inner ℂ u' y := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => exact ⟨u, rfl, fun y => by rw [cht_self]; exact hu y⟩
    | succ m h ih =>
      obtain ⟨u', h1, h2⟩ := ih
      refine ⟨𝒯.J m u', (e.ι_J m u').trans h1, fun y => ?_⟩
      have h3 : inner ℂ (𝒯.J m u') (𝒯.Nd m y) = 0 := by
        rw [Tw.Nd, dgo_apply, inner_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        have h4 : inner ℂ (𝒯.J m u') ((𝒯.r m) k) = 0 := by
          rw [← inner_conj_symm]
          have h5 : inner ℂ ((𝒯.r m) k) (𝒯.J m u') = 0 := inner_V_r (𝒯.range m) k _
          rw [h5, map_zero]
        rw [inner_smul_right, h4, mul_zero]
      rw [cht_succ (h := h), add_apply, inner_add_right, h3, add_zero]
      exact inner_jm_gm_eq _ h2 y
  refine e.closed_induction (p := fun x => inner ℂ (e.ι (n + 1) u) (e.st n x) = z * inner ℂ (e.ι (n + 1) u) x)
    (isClosed_eq (continuous_const.inner (e.st n).continuous)
      (continuous_const.mul (continuous_const.inner continuous_id))) (n + 1) (fun m hm y => ?_) x
  obtain ⟨u', h1, h2⟩ := key m hm
  rw [e.st_ι n m ((Nat.le_succ n).trans hm), ← cht_left, ← h1, (e.ι m).inner_map_map, (e.ι m).inner_map_map]
  exact h2 y

/-! ### The spectrum -/

/-- The product of two operators that are sums of an operator on the copies and a diagonal operator. -/
theorem Tw.gm_add_mul (𝒯 : Tw Sig) (n : ℕ) (A B : 𝒯.E n →L[ℂ] 𝒯.E n) (μ ν : (𝒯.κ n) → ℂ) :
    (gm (𝒯.V n) A + dgo (𝒯.r n) μ) * (gm (𝒯.V n) B + dgo (𝒯.r n) ν) =
      gm (𝒯.V n) (A * B) + dgo (𝒯.r n) fun k => μ k * ν k := by
  have hr := (𝒯.range n)
  have e1 : gm (𝒯.V n) A * dgo (𝒯.r n) ν = 0 := ContinuousLinearMap.ext fun x => by
    change gm (𝒯.V n) A (dgo (𝒯.r n) ν x) = 0
    rw [dgo_apply, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, gm, cj_apply, hr k, map_zero, map_zero, smul_zero]
  have e2 : dgo (𝒯.r n) μ * gm (𝒯.V n) B = 0 := ContinuousLinearMap.ext fun x =>
    dgo_eq_zero _ _ fun k => inner_V_r hr k _
  rw [add_mul, mul_add, mul_add, e1, e2, add_zero, zero_add, dgo_mul (𝒯.ortho n), gm_mul]

/-- `Γ_n(1)` plus the diagonal operator with entries `1` is the identity. -/
theorem Tw.gm_one (𝒯 : Tw Sig) (n : ℕ) : gm (𝒯.V n) 1 + dgo (𝒯.r n) (fun _ => 1) = 1 :=
  ContinuousLinearMap.ext fun x => by
    have h1 := (𝒯.full n) x
    have h2 : gm (𝒯.V n) 1 x = 𝒯.V n (iadj (𝒯.V n) x) := by
      rw [gm, cj_apply]
      rfl
    rw [add_apply, h2, dgo_apply]
    simp only [one_mul]
    exact h1.symm

theorem Emt.spectrum_subset (hSc : IsClosed Sig) (hS0 : (0 : ℂ) ∈ Sig) : spectrum ℂ e.T ⊆ Sig := by
  intro z hz
  by_contra hzS
  -- a large `n`
  obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 hSc.isOpen_compl z hzS
  have hdist : ∀ w ∈ Sig, ρ ≤ ‖w - z‖ := fun w hw => by
    by_contra hcon
    refine hρS ?_ hw
    rw [Metric.mem_ball, dist_eq_norm]
    exact not_le.1 hcon
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ρ⁻¹
  set n := n₀ + 1 with hn
  set t : ℝ := (n₀ : ℝ) + 2 with ht
  have ht1 : 1 ≤ t := by
    have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
    linarith
  have ht0 : 0 < t := by linarith
  have htρ : 1 / t ≤ ρ := by
    rw [one_div]
    exact inv_le_of_inv_le₀ hρ (by linarith)
  have hz0 : 1 / t ≤ ‖z‖ := by
    have h1 := hdist 0 hS0
    rw [zero_sub, norm_neg] at h1
    exact htρ.trans h1
  obtain ⟨R₀, hR1, hR2, hR3⟩ := exists_resolvent (𝒯.pw n) (𝒯.nS n) ht1 hz0
  set b : ℝ := (𝒯.d n) * t ^ (𝒯.d n) with hb
  have hd := 𝒯.d_pos n
  have hd1 : (1 : ℝ) ≤ (𝒯.d n) := by exact_mod_cast hd
  have htd : t ≤ t ^ (𝒯.d n) := by
    calc t = t ^ 1 := (pow_one t).symm
      _ ≤ _ := pow_le_pow_right₀ ht1 hd
  have hbt : t ≤ b := by
    rw [hb]
    nlinarith [pow_pos ht0 (𝒯.d n)]
  have hb0 : 0 < b := by linarith
  have hent : ∀ m k, ‖((𝒯.ν m) k - z)⁻¹‖ ≤ b := fun m k => by
    rw [norm_inv]
    refine (inv_le_of_inv_le₀ ht0 ?_).trans hbt
    rw [← one_div]
    exact htρ.trans (hdist _ ((𝒯.mem m) k))
  -- the inverses on the later levels
  let g : ∀ m, n ≤ m → 𝒯.E m →L[ℂ] 𝒯.E m := fun m h =>
    Nat.leRec (motive := fun m _ => 𝒯.E m →L[ℂ] 𝒯.E m) R₀
      (fun k _ R => gm (𝒯.V k) R + dgo (𝒯.r k) fun j => ((𝒯.ν k) j - z)⁻¹) h
  have g0 : g n le_rfl = R₀ := Nat.leRec_self _ _
  have gs : ∀ m (h : n ≤ m), g (m + 1) (h.trans (Nat.le_succ m)) =
      gm (𝒯.V m) (g m h) + dgo (𝒯.r m) fun j => ((𝒯.ν m) j - z)⁻¹ := fun m h => Nat.leRec_succ _ _ h
  have hgc : Compat 𝒯 n g := fun m h x => by
    rw [gs m h, add_apply, 𝒯.dgo_J, add_zero]
    exact gm_jm _ _ _
  have hgb : ∀ m h, ‖g m h‖ ≤ b := fun m h => by
    induction m, h using Nat.le_induction with
    | base => rw [g0]; exact hR3
    | succ m h ih =>
      rw [gs m h]
      exact 𝒯.norm_gm_add_le m hb0.le ih fun k => hent m k
  have hginv : ∀ m h, (cht 𝒯 n (𝒯.S n) m h - z • 1) * g m h = 1 ∧
      g m h * (cht 𝒯 n (𝒯.S n) m h - z • 1) = 1 := by
    intro m h
    induction m, h using Nat.le_induction with
    | base => rw [g0, cht_self]; exact ⟨hR1, hR2⟩
    | succ m h ih =>
      have e1 : cht 𝒯 n (𝒯.S n) (m + 1) (h.trans (Nat.le_succ m)) - z • 1 =
          gm (𝒯.V m) (cht 𝒯 n (𝒯.S n) m h - z • 1) + dgo (𝒯.r m) fun k => (𝒯.ν m) k - z := by
        have e2 : gm (𝒯.V m) (cht 𝒯 n (𝒯.S n) m h - z • 1) =
            gm (𝒯.V m) (cht 𝒯 n (𝒯.S n) m h) - z • gm (𝒯.V m) 1 := by
          rw [← gm_smul, gm_sub]
        have e3 : (dgo (𝒯.r m) fun k => (𝒯.ν m) k - z) = 𝒯.Nd m - z • dgo (𝒯.r m) fun _ => 1 := by
          rw [Tw.Nd, dgo_smul, dgo_sub]
          simp only [mul_one]
        rw [cht_succ (h := h), e2, e3]
        conv_lhs => rw [← 𝒯.gm_one m]
        rw [smul_add]
        abel
      have hne : ∀ k, (𝒯.ν m) k - z ≠ 0 := fun k h0 => by
        have h1 := hdist _ ((𝒯.mem m) k)
        rw [h0, norm_zero] at h1
        linarith
      rw [e1, gs m h, 𝒯.gm_add_mul, 𝒯.gm_add_mul, ih.1, ih.2]
      simp only [mul_inv_cancel₀ (hne _), inv_mul_cancel₀ (hne _)]
      exact ⟨𝒯.gm_one m, 𝒯.gm_one m⟩
  obtain ⟨A, hA, hAι⟩ := e.exists_lim hgc hb0.le hgb
  have hAr : (e.st n - z • 1) * A = 1 := e.ext n fun m hm y => by
    have h1 := DFunLike.congr_fun (hginv m hm).1 y
    change e.st n (A (e.ι m y)) - z • A (e.ι m y) = e.ι m y
    rw [hAι m hm, e.st_ι n m hm, ← map_smul, ← map_sub]
    exact congrArg (e.ι m) h1
  have hAl : A * (e.st n - z • 1) = 1 := e.ext n fun m hm y => by
    have h1 := DFunLike.congr_fun (hginv m hm).2 y
    change A (e.st n (e.ι m y) - z • e.ι m y) = e.ι m y
    rw [e.st_ι n m hm, ← map_smul, ← map_sub, hAι m hm]
    exact congrArg (e.ι m) h1
  -- a small perturbation
  have hsmall : ‖A * (e.T - e.st n)‖ < 1 := by
    have h1 := 𝒯.small n
    have h6 : (n : ℝ) + 1 = t := by
      rw [hn, ht]
      push_cast
      ring
    rw [h6] at h1
    have h2 := e.norm_T_sub_le n
    have h3 : 2 * b * 𝒯.lam n ≤ 1 := by
      have h4 : 0 < t ^ (𝒯.d n) := by positivity
      have h5 : 2 * ((𝒯.d n) : ℝ) * 𝒯.lam n ≤ (t ^ (𝒯.d n))⁻¹ := h1
      calc 2 * b * 𝒯.lam n = t ^ (𝒯.d n) * (2 * ((𝒯.d n) : ℝ) * 𝒯.lam n) := by rw [hb]; ring
        _ ≤ t ^ (𝒯.d n) * (t ^ (𝒯.d n))⁻¹ := mul_le_mul_of_nonneg_left h5 h4.le
        _ = 1 := mul_inv_cancel₀ h4.ne'
    have h4 : ‖A * (e.T - e.st n)‖ ≤ b * 𝒯.lam n :=
      (norm_mul_le _ _).trans (mul_le_mul hA h2 (norm_nonneg _) hb0.le)
    linarith
  have hunit : IsUnit (1 + A * (e.T - e.st n)) := by
    have h1 : ‖-(A * (e.T - e.st n))‖ < 1 := by rwa [norm_neg]
    have h2 := isUnit_one_sub_of_norm_lt_one h1
    rwa [sub_neg_eq_add] at h2
  have hst : IsUnit (e.st n - z • 1) := ⟨⟨_, A, hAr, hAl⟩, rfl⟩
  have hprod : e.T - z • 1 = (e.st n - z • 1) * (1 + A * (e.T - e.st n)) := by
    rw [mul_add, mul_one, ← mul_assoc, hAr, one_mul]
    abel
  have h1 : IsUnit (e.T - z • 1) := by
    rw [hprod]
    exact hst.mul hunit
  refine hz ?_
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one, ← neg_sub]
  exact h1.neg


/-- `Σ ⊆ σ(T)` if the entries of the diagonal parts come close to every point of `Σ` infinitely often. -/
theorem Emt.subset_spectrum
    (hN : ∀ z ∈ Sig, ∀ ε > 0, ∀ N, ∃ n ≥ N, ∃ k, ‖(𝒯.ν n) k - z‖ < ε) : Sig ⊆ spectrum ℂ e.T := by
  intro z hz hres
  obtain ⟨u, hu⟩ : IsUnit (e.T - z • (1 : H →L[ℂ] H)) := by
    have h1 := hres.neg
    rwa [Algebra.algebraMap_eq_smul_one, neg_sub] at h1
  set B : H →L[ℂ] H := ↑u⁻¹ with hB
  have huB : ∀ y, e.T (B y) - z • B y = y := fun y => by
    have h1 : (e.T - z • (1 : H →L[ℂ] H)) * B = 1 := by rw [← hu]; exact u.mul_inv
    exact DFunLike.congr_fun h1 y
  have hpos : (0 : ℝ) < 1 / (2 * ‖B‖ + 2) := by positivity
  obtain ⟨N, hN1⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨m, hm, k, hnear⟩ := hN z hz _ hpos N
  set r := (𝒯.r m) k with hr
  have r1 : ‖r‖ = 1 := (𝒯.ortho m).1 k
  have g1 : ‖e.ι (m + 1) r‖ = 1 := by rw [(e.ι _).norm_map, r1]
  set y := B (e.ι (m + 1) r) with hy
  have hyn : ‖y‖ ≤ ‖B‖ := (B.le_opNorm _).trans (le_of_eq (by rw [g1, mul_one]))
  have h2 : inner ℂ (e.ι (m + 1) r) (e.T y - z • y) = 1 := by
    rw [hy, huB, (e.ι _).inner_map_map, inner_self_eq_norm_sq_to_K, r1]
    simp
  have h4 : inner ℂ (e.ι (m + 1) r) (e.st m y) = (𝒯.ν m) k * inner ℂ (e.ι (m + 1) r) y := by
    refine e.inner_st m (fun x => ?_) y
    rw [add_apply, inner_add_right, inner_gm_of_iadj _ ((𝒯.range m) k), zero_add, Tw.Nd,
      inner_dgo (𝒯.ortho m)]
  have h5 : inner ℂ (e.ι (m + 1) r) (e.T y - z • y) =
      inner ℂ (e.ι (m + 1) r) ((e.T - e.st m) y) + ((𝒯.ν m) k - z) * inner ℂ (e.ι (m + 1) r) y := by
    have h6 : e.T y - z • y = (e.T - e.st m) y + e.st m y - z • y := by rw [sub_apply, sub_add_cancel]
    rw [h6, inner_sub_right, inner_add_right, h4, inner_smul_right]
    ring
  have h6 : ‖inner ℂ (e.ι (m + 1) r) ((e.T - e.st m) y)‖ ≤ (1 / 2 : ℝ) ^ m * ‖B‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [g1, one_mul]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((e.norm_T_sub_le m).trans (𝒯.lam_le_pow m)) hyn (norm_nonneg _) (by positivity))
  have h7 : ‖((𝒯.ν m) k - z) * inner ℂ (e.ι (m + 1) r) y‖ ≤ 1 / (2 * ‖B‖ + 2) * ‖B‖ := by
    rw [norm_mul]
    refine mul_le_mul hnear.le ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) hpos.le
    rw [g1, one_mul]
    exact hyn
  have h8 : (1 / 2 : ℝ) ^ m * ‖B‖ ≤ 1 / (2 * ‖B‖ + 2) * ‖B‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans hN1.le
  have h9 : 1 / (2 * ‖B‖ + 2) * ‖B‖ < 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  have h10 : (1 : ℝ) ≤ (1 / 2 : ℝ) ^ m * ‖B‖ + 1 / (2 * ‖B‖ + 2) * ‖B‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ ≤ _ := by
        rw [← h2, h5]
        exact (norm_add_le _ _).trans (add_le_add h6 h7)
  linarith

/-- **The spectrum of the limit operator.** -/
theorem Emt.spectrum_eq (hSc : IsClosed Sig) (hS0 : (0 : ℂ) ∈ Sig)
    (hN : ∀ z ∈ Sig, ∀ ε > 0, ∀ N, ∃ n ≥ N, ∃ k, ‖(𝒯.ν n) k - z‖ < ε) : spectrum ℂ e.T = Sig :=
  Set.Subset.antisymm (e.spectrum_subset hSc hS0) (e.subset_spectrum hN)

end Limit

/-- The space of the limit can be taken to be `ℓ²`. -/
theorem exists_emt (𝒯 : Tw Sig) (h0 : 0 < Module.finrank ℂ (𝒯.E 0)) (h2 : ∀ n, 2 ≤ Fintype.card (𝒯.K n)) :
    Nonempty (Emt 𝒯 ell2) := by
  have hle : ∀ n, 2 * Module.finrank ℂ (𝒯.E n) ≤ Module.finrank ℂ (𝒯.E (n + 1)) := fun n => by
    have h1 := LinearMap.finrank_le_finrank_of_injective (f := (𝒯.V n).toLinearMap) (𝒯.V n).injective
    rw [finrank_piLp] at h1
    exact (Nat.mul_le_mul_right _ (h2 n)).trans h1
  have hpos : ∀ n, 0 < Module.finrank ℂ (𝒯.E n) := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih =>
      have := hle n
      omega
  obtain ⟨ι, h3, h4⟩ := exists_embedding 𝒯.E 𝒯.J (fun n => by
    have h5 := hle n
    have h6 := hpos n
    omega) h0
  exact ⟨⟨ι, h3, h4⟩⟩

end FinInv.CompLat
