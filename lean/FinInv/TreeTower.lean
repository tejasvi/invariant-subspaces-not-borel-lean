import FinInv.TreeEmb

/-!
# The limit space is `ℓ²`, and the approximating operators are determined by finite data

The notation is that of `FinInv/CompLatLimit.lean` and `FinInv/TreeEmb.lean`. Let `𝒯` be a tower with `Σ = {0}`, and for
every `n` let `d_n` be data `ω^n_j : E_n → ℓ²`, `j ∈ ℕ`, and `p_n` such that `d_{n+1}` belongs to `d_n` by one step
(`EStep`). Suppose that there are at least two copies in every step, and that infinitely many of the families `r_n` are
not empty.

* `exists_level_zero`: every vector `ω^k_j(x)` is of the form `ω^m_0(y)`. By the relation of a step it is
  of the form `ω^{k+1}_{j'}(y)` with `j' = ⌊j/N⌋ < j`, if `j > 0`.
* `exists_row`: for every `q ≥ p_n` and every `i` there are `k ≥ n`, `j` and `l` such that the vector `b_{q,i}` of the
  row `q` is `ω^{k+1}_j(r_l)`.
* `exists_emt_of`: the maps `ω^n_0` are compatible with the inclusions of the tower, and the union of their ranges is
  dense in `ℓ²`. So they form an `Emt`.
* `st_ω`, `st_bb`: the operator `Ŝ_n` (`e.st n`) maps `ω^n_j(x)` to `ω^n_j(S_n x)`, and it is `0` on the rows `q ≥ p_n`.
* `ext_of`: an operator with these properties is determined by `S_n`, `ω^n` and `p_n`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Tree

open ISP ISP.Base41 FinInv.Base0 FinInv.CompLat Classical Filter Topology

section Tower

variable {𝒯 : Tw {0}} {d : ∀ n, EmbD (𝒯.E n)} (hd : ∀ n, EStep (𝒯.V n) (𝒯.r n) (d n) (d (n + 1)))
  (hK : ∀ n, 2 ≤ Fintype.card (𝒯.K n))
include hd

theorem ω_J (n : ℕ) (x : 𝒯.E n) : (d (n + 1)).ω 0 (𝒯.J n x) = (d n).ω 0 x := by
  obtain ⟨N, hN, c, -, c0, h⟩ := (hd n).copies
  have h1 := h 0 ⟨0, hN⟩ x
  rw [mul_zero] at h1
  refine Eq.trans ?_ h1.symm
  refine congrArg _ (congrArg (𝒯.V n) (piLp_ext fun k => ?_))
  exact congrArg (· • x) (c0 k).symm

theorem p_step (n : ℕ) : (d n).p ≤ (d (n + 1)).p ∧ (d (n + 1)).p ≤ (d n).p + 1 := by
  rcases isEmpty_or_nonempty (𝒯.κ n) with h | h
  · rw [(hd n).rows' h]
    exact ⟨le_rfl, Nat.le_succ _⟩
  · rw [((hd n).rows h).1]
    exact ⟨Nat.le_succ _, le_rfl⟩

theorem p_mono : Monotone fun n => (d n).p := monotone_nat_of_le_succ fun n => (p_step hd n).1

variable (hκ : ∀ N, ∃ n ≥ N, Nonempty (𝒯.κ n))
include hκ

theorem exists_lt_p (q : ℕ) : ∃ n, q < (d n).p := by
  induction q with
  | zero =>
    obtain ⟨n, -, hn⟩ := hκ 0
    exact ⟨n + 1, by rw [((hd n).rows hn).1]; exact Nat.succ_pos _⟩
  | succ q ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm, hm'⟩ := hκ n
    refine ⟨m + 1, ?_⟩
    rw [((hd m).rows hm').1]
    exact Nat.succ_lt_succ (hn.trans_le (p_mono hd hm))

/-- **The rows.** -/
theorem exists_row {n q : ℕ} (hq : (d n).p ≤ q) (i : ℕ) :
    ∃ k ≥ n, ∃ j l, bb q i = (d (k + 1)).ω j (𝒯.r k l) := by
  have h := exists_lt_p hd hκ q
  obtain ⟨m, hm, hmin⟩ : ∃ m, q < (d m).p ∧ ∀ k < m, ¬ q < (d k).p :=
    ⟨Nat.find h, Nat.find_spec h, fun k => Nat.find_min h⟩
  have hnm : n < m := by
    by_contra hcon
    exact absurd (hm.trans_le (p_mono hd (not_lt.1 hcon))) (not_lt.2 hq)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have h1 := not_lt.1 (hmin k (Nat.lt_succ_self k))
  have h2 := (p_step hd k).2
  have h3 : (d k).p = q := by omega
  rcases isEmpty_or_nonempty (𝒯.κ k) with h4 | h4
  · rw [(hd k).rows' h4] at hm
    omega
  · obtain ⟨j, l, h5⟩ := ((hd k).rows h4).2 i
    rw [h3] at h5
    exact ⟨k, by omega, j, l, h5⟩

include hK

omit hκ in
/-- **Reduction to the index `0`.** -/
theorem exists_level_zero (j : ℕ) : ∀ k (x : 𝒯.E k), ∃ m, ∃ y : 𝒯.E m, (d k).ω j x = (d m).ω 0 y := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro k x
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨k, x, rfl⟩
    · obtain ⟨N, hN, c, hNK, -, h⟩ := (hd k).copies
      have hN2 : 1 < N := hNK ▸ hK k
      have h1 := h (j / N) ⟨j % N, Nat.mod_lt _ hN⟩ x
      rw [show N * (j / N) + ((⟨j % N, Nat.mod_lt _ hN⟩ : Fin N) : ℕ) = j from Nat.div_add_mod j N] at h1
      rw [h1]
      exact ih _ (Nat.div_lt_self hj hN2) _ _

/-- The isometry `ω^n_0`. -/
noncomputable def emi {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (d : EmbD E) : E →ₗᵢ[ℂ] ell2 where
  toLinearMap := d.ω 0
  norm_map' x := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 := d.inner_ω 0 0 x x
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact Complex.ofReal_injective (by rw [Complex.ofReal_pow, Complex.ofReal_pow]; exact h1)

/-- **The limit space.** -/
theorem exists_emt_of : ∃ e : Emt 𝒯 ell2, ∀ n x, e.ι n x = (d n).ω 0 x := by
  have hmono : ∀ {n m : ℕ}, n ≤ m → ∀ x : 𝒯.E n, ∃ y : 𝒯.E m, (d m).ω 0 y = (d n).ω 0 x := fun {n m} h => by
    induction m, h using Nat.le_induction with
    | base => exact fun x => ⟨x, rfl⟩
    | succ m _ ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      exact ⟨𝒯.J m y, (ω_J hd m y).trans hy⟩
  let U : ℕ → Submodule ℂ ell2 := fun n => LinearMap.range ((d n).ω 0)
  have hdir : Directed (· ≤ ·) U := (monotone_nat_of_le_succ (f := U) fun n => by
    rintro _ ⟨x, rfl⟩
    exact ⟨𝒯.J n x, ω_J hd n x⟩).directed_le
  have hdense : (⨆ n, U n).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    refine (Submodule.eq_bot_iff _).2 fun h hh => ?_
    have h1 : ∀ m (y : 𝒯.E m), inner ℂ ((d m).ω 0 y) h = (0 : ℂ) := fun m y =>
      (Submodule.mem_orthogonal _ _).1 hh _ (Submodule.mem_iSup_of_mem m ⟨y, rfl⟩)
    have h2 : ∀ k j (x : 𝒯.E k), inner ℂ ((d k).ω j x) h = (0 : ℂ) := fun k j x => by
      obtain ⟨m, y, h3⟩ := exists_level_zero hd hK j k x
      rw [h3]
      exact h1 m y
    refine (d 0).full h (h2 0) fun q i hq => ?_
    obtain ⟨k, -, j, l, h3⟩ := exists_row hd hκ hq i
    rw [h3]
    exact h2 _ _ _
  refine ⟨{ ι := fun n => emi (d n), ι_J := ω_J hd, dense := fun x ε hε => ?_ }, fun _ _ => rfl⟩
  have h1 : x ∈ closure ((⨆ n, U n : Submodule ℂ ell2) : Set ell2) := by
    rw [← Submodule.topologicalClosure_coe, hdense]
    trivial
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 h1 ε hε
  obtain ⟨n, z, rfl⟩ := (Submodule.mem_iSup_of_directed U hdir).1 hy
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨w, hw⟩ := hmono hm z
  refine ⟨w, ?_⟩
  change ‖(d m).ω 0 w - x‖ < ε
  rw [hw, ← dist_eq_norm, dist_comm]
  exact hxy

/-! ### The approximating operators -/

omit hκ in
theorem cht_V (n k : ℕ) (h : n ≤ k) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (y : PiLp 2 fun _ : 𝒯.K k => 𝒯.E k) :
    cht 𝒯 n G (k + 1) (h.trans (Nat.le_succ k)) (𝒯.V k y) = 𝒯.V k (WithLp.toLp 2 fun i => cht 𝒯 n G k h (y i)) := by
  have h1 : 𝒯.Nd k = 0 := ContinuousLinearMap.ext fun x => by
    rw [Tw.Nd, dgo_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [show 𝒯.ν k l = 0 from 𝒯.mem k l, zero_mul, zero_smul]
  rw [cht_succ, h1, add_zero, gm, cj_apply_map]
  rfl

omit hκ in
theorem cht_r (n k : ℕ) (h : n ≤ k) (G : 𝒯.E n →L[ℂ] 𝒯.E n) (l : 𝒯.κ k) :
    cht 𝒯 n G (k + 1) (h.trans (Nat.le_succ k)) (𝒯.r k l) = 0 := by
  have h1 : 𝒯.Nd k = 0 := ContinuousLinearMap.ext fun x => by
    rw [Tw.Nd, dgo_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [show 𝒯.ν k l = 0 from 𝒯.mem k l, zero_mul, zero_smul]
  rw [cht_succ (h := h), h1, add_zero, gm, cj_apply, 𝒯.range, map_zero, map_zero]

variable {e : Emt 𝒯 ell2} (he : ∀ n x, e.ι n x = (d n).ω 0 x)
include he

omit hκ in
theorem st_ω_aux (n j : ℕ) : ∀ k (h : n ≤ k) (x : 𝒯.E k),
    e.st n ((d k).ω j x) = (d k).ω j (cht 𝒯 n (𝒯.S n) k h x) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro k h x
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [← he, e.st_ι n k h, he]
    · obtain ⟨N, hN, c, hNK, -, h0⟩ := (hd k).copies
      have hN2 : 1 < N := hNK ▸ hK k
      have h1 := h0 (j / N) ⟨j % N, Nat.mod_lt _ hN⟩
      rw [show N * (j / N) + ((⟨j % N, Nat.mod_lt _ hN⟩ : Fin N) : ℕ) = j from Nat.div_add_mod j N] at h1
      rw [h1, h1, ih _ (Nat.div_lt_self hj hN2) (k + 1) (h.trans (Nat.le_succ k)), cht_V hd hK]
      refine congrArg _ (congrArg (𝒯.V k) (piLp_ext fun i => ?_))
      exact map_smul _ _ _

omit hκ in
/-- **The operator `Ŝ_n`** on the ranges of `ω^n_j`. -/
theorem st_ω (n j : ℕ) (x : 𝒯.E n) : e.st n ((d n).ω j x) = (d n).ω j (𝒯.S n x) := by
  rw [st_ω_aux hd hK he n j n le_rfl, cht_self]

/-- **The operator `Ŝ_n`** on the later rows. -/
theorem st_bb (n q i : ℕ) (hq : (d n).p ≤ q) : e.st n (bb q i) = 0 := by
  obtain ⟨k, hk, j, l, h⟩ := exists_row hd hκ hq i
  rw [h, st_ω_aux hd hK he n j (k + 1) (hk.trans (Nat.le_succ k)), cht_r hd hK n k hk, map_zero]

end Tower

/-- **The operator is determined** by its values on the ranges and on the later rows. -/
theorem ext_of {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (d : EmbD E) {A B : ell2 →L[ℂ] ell2}
    (h1 : ∀ j x, A (d.ω j x) = B (d.ω j x)) (h2 : ∀ q i, d.p ≤ q → A (bb q i) = B (bb q i)) : A = B := by
  let M : Submodule ℂ ell2 := (A.toLinearMap).eqLocus B.toLinearMap
  have hM : IsClosed (M : Set ell2) := isClosed_eq A.continuous B.continuous
  have h3 : M.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff]
    refine (Submodule.eq_bot_iff _).2 fun h hh => ?_
    exact d.full h (fun j x => (Submodule.mem_orthogonal _ _).1 hh _ (h1 j x)) fun q i hq =>
      (Submodule.mem_orthogonal _ _).1 hh _ (h2 q i hq)
  rw [hM.submodule_topologicalClosure_eq] at h3
  exact ContinuousLinearMap.ext fun x => (h3 ▸ Submodule.mem_top : x ∈ M)

end FinInv.Tree
