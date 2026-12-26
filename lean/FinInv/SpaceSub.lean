import FinInv.SpacePhi
import FinInv.CompLatClus

/-!
# The subspaces `ℋ_a`

The notation is that of `FinInv/SpacePhi.lean`. For `a ∈ Z` let `Ha a` be the range of the projection `Φ(a)`. This file
proves the statements on these spaces that correspond to the second part of Proposition 5.3, to Lemma 5.4 and to
Proposition 5.5 of T. S. Tomar, "Operators with a prescribed space of invariant subspaces". The proofs are essentially
those of the paper.

* `Ha_mem_Lat`: `Ha a` is invariant under `T`. For `x ∈ Ha a` and `x_n = P_n x` the numbers
  `∑_v ν_n(a)(v) ‖x_n - p_v x_n‖²` tend to `0`, and `S_n` leaves the range of `p_v` invariant.
* `prop_near`: let `K` be a set of elements of `L_n`, let `τ` be a number, and let `y ∈ E_n` be such that `p_k y = τ y`
  for all `k ∈ K`. If all ancestors of `z ∈ L_{n+d}` in `L_n` belong to `K`, then `‖p_z y - τ y‖ ≤ 4 λ_n ‖y‖`.
  `Phi_near`: so `‖Φ(a)y - τ y‖ ≤ 4 λ_n ‖y‖` if `p_k y = τ y` for all ancestors `k` of `a` in `L_n`. This is used for
  `τ = 0` and `τ = 1`.
* `Ha_inf`: `Ha a ∩ Ha b = 0`. For even `n` the projection of a vector of `Ha a` to `E_n` is almost in the sum of the
  blocks whose rows are ancestors of `a` (`row_near`), and `a` and `b` do not have common ancestors.
* `Ha_sup`: a vector orthogonal to `Ha a` and `Ha b` is `0`. For odd `n` such a vector is almost orthogonal to all
  blocks whose column is not an ancestor of `a`, or not an ancestor of `b`.
* `not_finiteDimensional_Ha`, `not_finiteDimensional_Ha_orth`: the dimension and the codimension, with the block
  `(1, 0)`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Space

open Polynomial FinInv.Base0 FinInv.Q81 FinInv.CompLat ISP ISP.Base41 Classical Filter Topology

universe u

/-- The square of the norm of a convex combination. -/
theorem norm_sq_convex {S : Type} [Fintype S] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {c : S → ℝ}
    (hc : IsProb Finset.univ c) (f : S → F) : ‖∑ v, ((c v : ℝ) : ℂ) • f v‖ ^ 2 ≤ ∑ v, c v * ‖f v‖ ^ 2 := by
  obtain ⟨r, hr⟩ : ∃ r, r = ∑ v, c v * ‖f v‖ := ⟨_, rfl⟩
  have h1 : ‖∑ v, ((c v : ℝ) : ℂ) • f v‖ ≤ r := by
    rw [hr]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc.nonneg v)]
  have h2 : 0 ≤ ∑ v, c v * (‖f v‖ - r) ^ 2 := Finset.sum_nonneg fun v _ => mul_nonneg (hc.nonneg v) (sq_nonneg _)
  have h3 : ∑ v, c v * (‖f v‖ - r) ^ 2 = ∑ v, c v * ‖f v‖ ^ 2 - r ^ 2 := by
    have h4 : ∀ v, c v * (‖f v‖ - r) ^ 2 = c v * ‖f v‖ ^ 2 - 2 * r * (c v * ‖f v‖) + r ^ 2 * c v := fun v => by ring
    rw [Finset.sum_congr rfl fun v _ => h4 v, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hc.sum, ← hr]
    ring
  rw [h3] at h2
  linarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]

section Sub

variable {X : Type u} [TopologicalSpace X] {Z : Set X} {o ω : X} {sc : Scheme X Z o ω} {mp : ∀ n, Maps (sc.b n)}
  {Sig : Set ℂ} {ζ : ℕ → ℂ} {R : Run (sysOf sc mp) Sig ζ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (e : Emt R.tw H)

/-- The space `ℋ_a`. -/
noncomputable def Ha (a : X) : Submodule ℂ H := (Phi e a).toLinearMap.eqLocus LinearMap.id

theorem mem_Ha {a : X} {x : H} : x ∈ Ha e a ↔ Phi e a x = x := Iff.rfl

theorem isClosed_Ha (a : X) : IsClosed (Ha e a : Set H) := isClosed_eq (Phi e a).continuous continuous_id

theorem Phi_mem_Ha {a : X} (ha : a ∈ Z) (x : H) : Phi e a x ∈ Ha e a := DFunLike.congr_fun (Phi_idem e ha) x

theorem mem_Ha_orth {a : X} (ha : a ∈ Z) {x : H} : x ∈ (Ha e a)ᗮ ↔ Phi e a x = 0 := by
  constructor
  · intro h
    have h1 := (Submodule.mem_orthogonal _ _).1 h _ (Phi_mem_Ha e ha (Phi e a x))
    rw [(mem_Ha e).1 (Phi_mem_Ha e ha x), inner_Phi] at h1
    have h2 := (Submodule.mem_orthogonal _ _).1 h _ (Phi_mem_Ha e ha x)
    rw [← (mem_Ha e).1 (Phi_mem_Ha e ha x), inner_Phi] at h2
    exact inner_self_eq_zero.1 h2
  · intro h
    refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
    rw [← (mem_Ha e).1 hu, inner_Phi, h, inner_zero_right]

theorem tendsto_io_pj (x : H) : Tendsto (fun n => io e n (pj e n x)) atTop (𝓝 x) := by
  have h1 := tendsto_ph e ω x
  rw [Phi_ω] at h1
  refine h1.congr fun n => ?_
  rw [ph_apply, qh_apply, sc.ν_ω, Finset.sum_eq_single ktop (fun v _ hv => by
    rw [dir_ne hv, Complex.ofReal_zero, zero_smul]) fun h => absurd (Finset.mem_univ _) h, dir_self, Complex.ofReal_one,
    one_smul, sp_top]

theorem tendsto_ph_of {a : X} {x : ℕ → H} {y : H} (h : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => ph e n a (x n)) atTop (𝓝 (Phi e a y)) := by
  have h1 : Tendsto (fun n => ph e n a (x n - y)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => norm_ph_le e n a _) ?_
    exact tendsto_iff_norm_sub_tendsto_zero.1 h
  have h2 := h1.add (tendsto_ph e a y)
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  rw [map_sub, sub_add_cancel]

/-! ### Invariance -/

/-- `S_n` leaves the range of `p_v` invariant. -/
theorem sp_S (n : ℕ) (s : Bool) (v : KX (sc.V n)) (x : (R.st n).lv.E) :
    sp R n s v ((R.st n).lv.S (sp R n s v x)) = (R.st n).lv.S (sp R n s v x) := by
  refine selProj_of_mem _ fun p hp => ?_
  have h1 : (R.st n).lv.lev.pr p (sp R n s v x) = 0 :=
    selProj_mem (R.st n).lv.lev v x p hp
  have h2 := DFunLike.congr_fun ((R.st n).lv.lev.pr_comm p) (sp R n s v x)
  change (R.st n).lv.S ((R.st n).lv.lev.pr p _) = (R.st n).lv.lev.pr p ((R.st n).lv.S _) at h2
  rw [← h2, h1, map_zero]

/-- **Invariance.** -/
theorem Ha_mem_Lat (a : X) : Ha e a ∈ Lat e.T := by
  refine ⟨isClosed_Ha e a, fun x hx => ?_⟩
  have hx' := (mem_Ha e).1 hx
  obtain ⟨u, hu⟩ : ∃ u : ℕ → H, u = fun n => io e n ((R.st n).lv.S (pj e n x)) := ⟨_, rfl⟩
  have h1 : Tendsto u atTop (𝓝 (e.T x)) := by
    have h2 : Tendsto (fun n => e.st n (io e n (pj e n x))) atTop (𝓝 (e.T x)) :=
      ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := H) (F := H)).continuous.tendsto (e.T, x)).comp
        (e.tendsto_T.prodMk_nhds (tendsto_io_pj e x))
    refine h2.congr fun n => ?_
    rw [hu]
    exact e.st_self n _
  -- the estimate on the level `n`
  have h2 : ∀ n, ‖ph e n a (u n) - u n‖ ^ 2 ≤ ‖pj e n x‖ ^ 2 - (inner ℂ (ph e n a x) x : ℂ).re := fun n => by
    obtain ⟨y, hy⟩ : ∃ y, y = pj e n x := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = (R.st n).lv.S := ⟨_, rfl⟩
    have hν := sc.ν_prob n a
    have h3 : ph e n a (u n) - u n = io e n (∑ v, ((sc.ν n a v : ℝ) : ℂ) • (sp R n (sgn n) v (S y) - S y)) := by
      rw [hu]
      dsimp only
      rw [ph_io, ← hy, ← hS, ← map_sub, qh_apply]
      refine congrArg _ ?_
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hν.sum, Complex.ofReal_one, one_smul]
    have h4 : ∀ v, ‖sp R n (sgn n) v (S y) - S y‖ ≤ ‖y - sp R n (sgn n) v y‖ := fun v => by
      have h5 : sp R n (sgn n) v (S y) - S y =
          -(S (y - sp R n (sgn n) v y) - sp R n (sgn n) v (S (y - sp R n (sgn n) v y))) := by
        rw [map_sub, map_sub, hS, sp_S]
        abel
      rw [h5, norm_neg]
      refine (norm_sub_selProj_le _ _ _).trans ((S.le_opNorm _).trans ?_)
      exact mul_le_of_le_one_left (norm_nonneg _) (hS ▸ (R.st n).lv.lev.norm.le)
    have h5 : ∀ v, ‖y - sp R n (sgn n) v y‖ ^ 2 = ‖y‖ ^ 2 - ‖sp R n (sgn n) v y‖ ^ 2 := fun v => by
      have h6 := norm_sub_sq (𝕜 := ℂ) y (sp R n (sgn n) v y)
      have h7 : RCLike.re (inner ℂ y (sp R n (sgn n) v y) : ℂ) = ‖sp R n (sgn n) v y‖ ^ 2 := by
        rw [norm_sq_sp, inner_sp]
        rfl
      rw [h7] at h6
      linarith
    rw [h3, (io e n).norm_map]
    refine (norm_sq_convex hν _).trans ?_
    calc ∑ v, sc.ν n a v * ‖sp R n (sgn n) v (S y) - S y‖ ^ 2
        ≤ ∑ v, sc.ν n a v * (‖y‖ ^ 2 - ‖sp R n (sgn n) v y‖ ^ 2) := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (h4 v) 2).trans (h5 v).le) (hν.nonneg v)
      _ = ‖y‖ ^ 2 - (inner ℂ (qh R n a y) y : ℂ).re := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          rw [← Finset.sum_mul, hν.sum, one_mul, sum_norm_sq]
      _ = ‖pj e n x‖ ^ 2 - (inner ℂ (ph e n a x) x : ℂ).re := by rw [ph_apply, ← inner_pj, hy]
  have h3 : Tendsto (fun n => ‖pj e n x‖ ^ 2 - (inner ℂ (ph e n a x) x : ℂ).re) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => ‖pj e n x‖) atTop (𝓝 ‖x‖) := (tendsto_io_pj e x).norm.congr fun n => (io e n).norm_map _
    have h5 := (h4.pow 2).sub ((Complex.continuous_re.tendsto _).comp
      ((tendsto_ph e a x).inner (tendsto_const_nhds (x := x))) : Tendsto (fun n => (inner ℂ (ph e n a x) x : ℂ).re) _ _)
    have h6 : ‖x‖ ^ 2 - (inner ℂ (Phi e a x) x : ℂ).re = 0 := by
      rw [hx', inner_self_eq_norm_sq_to_K]
      norm_cast
      exact sub_self _
    rwa [h6] at h5
  have h4 : Tendsto (fun n => ‖ph e n a (u n) - u n‖ ^ 2) atTop (𝓝 (‖Phi e a (e.T x) - e.T x‖ ^ 2)) :=
    ((tendsto_ph_of e h1).sub h1).norm.pow 2
  have h5 : ‖Phi e a (e.T x) - e.T x‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto' h4 h3 h2
  have h6 : ‖Phi e a (e.T x) - e.T x‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 h6)

/-! ### Vectors that are fixed or annihilated -/

theorem sum_lam_le (n d : ℕ) : ∑ i ∈ Finset.range d, R.lam (n + i) ≤ 2 * R.lam n := by
  have h1 : ∑ i ∈ Finset.range d, R.lam (n + i) ≤ 2 * R.lam n - 2 * R.lam (n + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ]
      have h2 : R.lam (n + d + 1) ≤ R.lam (n + d) / 2 := (R.sp (n + d)).half
      have h3 : n + (d + 1) = n + d + 1 := rfl
      rw [h3]
      linarith
  linarith [R.lam_pos (n + d)]

/-- **The projections at later levels.** -/
theorem prop_near (τ : ℂ) (n : ℕ) (K : Set (KX (sc.V n))) (y : (R.st n).lv.E) (hy : ∀ k ∈ K, sp R n (sgn n) k y = τ • y)
    (d : ℕ) : ∀ z : KX (sc.V (n + d)), (∀ v ∈ anc sc.b n d z, v ∈ K) → ∀ y' : (R.st (n + d)).lv.E,
      io e (n + d) y' = io e n y →
      ‖sp R (n + d) (sgn (n + d)) z y' - τ • y'‖ ≤ 2 * (∑ i ∈ Finset.range d, R.lam (n + i)) * ‖y‖ := by
  induction d with
  | zero =>
    intro z hz y' hy'
    have h1 : y' = y := (io e n).injective hy'
    have h2 : sp R (n + 0) (sgn (n + 0)) z y' = τ • y' := by
      rw [h1]
      exact hy z (hz z rfl)
    rw [h2, sub_self, norm_zero, Finset.sum_range_zero, mul_zero, zero_mul]
  | succ d ih =>
    intro z hz y'' hy''
    obtain ⟨y', hy'⟩ := exists_lift e (Nat.le_add_right n d) y
    have h1 : y'' = R.J (n + d) y' := (io e (n + d + 1)).injective (by
      rw [io_J, hy']
      exact hy'')
    have h2 : ‖y'‖ = ‖y‖ := by rw [← (io e (n + d)).norm_map, hy', (io e n).norm_map]
    have h3 := one_level (R := R) (n + d) (sgn (n + d + 1)) z y'
    rw [h2] at h3
    have h4 : (R.sp (n + d)).V (cp fun i => sp R (n + d) (sgn (n + d)) ((mp (n + d)).φ i.2 z) y') - τ • R.J (n + d) y' =
        (R.sp (n + d)).V (cp fun i => sp R (n + d) (sgn (n + d)) ((mp (n + d)).φ i.2 z) y' - τ • y') := by
      rw [← cp_sub, map_sub]
      refine congrArg _ ?_
      have h5 : (cp fun _ : Bool × (mp (n + d)).A => τ • y') = τ • cp fun _ => y' := piLp_ext fun i => smul_comm _ _ _
      exact ((R.sp (n + d)).V.map_smul τ (cp fun _ => y')).symm.trans (congrArg _ h5.symm)
    have h5 : ‖(R.sp (n + d)).V (cp fun i => sp R (n + d) (sgn (n + d)) ((mp (n + d)).φ i.2 z) y' - τ • y')‖ ≤
        2 * (∑ i ∈ Finset.range d, R.lam (n + i)) * ‖y‖ := by
      rw [(R.sp (n + d)).V.norm_map]
      refine norm_cp_le ?_ fun i => ih _ (fun v hv => hz v ⟨_, (mp (n + d)).pos i.2 z, hv⟩) y' hy'
      exact mul_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => (R.lam_pos _).le)) (norm_nonneg y)
    rw [h1, Finset.sum_range_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((R.sp (n + d)).V (cp fun i =>
      sp R (n + d) (sgn (n + d)) ((mp (n + d)).φ i.2 z) y')) _).trans ?_
    rw [h4]
    refine (add_le_add h3 h5).trans (le_of_eq ?_)
    ring

/-- **The projection `Φ(a)`.** -/
theorem Phi_near (τ : ℂ) (n : ℕ) (a : X) (y : (R.st n).lv.E)
    (hy : ∀ k ∈ AncOf sc.b sc.ν n a, sp R n (sgn n) k y = τ • y) :
    ‖Phi e a (io e n y) - τ • io e n y‖ ≤ 4 * R.lam n * ‖y‖ := by
  refine le_of_tendsto ((tendsto_ph e a (io e n y)).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  obtain ⟨y', hy'⟩ := exists_lift e hN y
  have hν := sc.ν_prob (n + d) a
  have h1 : ph e (n + d) a (io e n y) - τ • io e n y =
      io e (n + d) (∑ v, ((sc.ν (n + d) a v : ℝ) : ℂ) • (sp R (n + d) (sgn (n + d)) v y' - τ • y')) := by
    rw [← hy', ph_io, ← map_smul, ← map_sub, qh_apply]
    refine congrArg _ ?_
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hν.sum, Complex.ofReal_one, one_smul]
  rw [h1, (io e (n + d)).norm_map]
  have h2 : ∑ v, ((sc.ν (n + d) a v : ℝ) : ℂ) • (sp R (n + d) (sgn (n + d)) v y' - τ • y') =
      ∑ v, ((sc.ν (n + d) a v : ℝ) : ℂ) •
        (if 0 < sc.ν (n + d) a v then sp R (n + d) (sgn (n + d)) v y' - τ • y' else 0) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h3
    · rfl
    · rw [le_antisymm (not_lt.1 h3) (hν.nonneg v), Complex.ofReal_zero, zero_smul, zero_smul]
  rw [h2]
  have h0 : 0 ≤ 4 * R.lam n * ‖y‖ := mul_nonneg (mul_nonneg (by norm_num) (R.lam_pos n).le) (norm_nonneg y)
  refine norm_convex_le hν fun v => ?_
  split_ifs with h3
  · refine (prop_near e τ n _ y hy d v (fun k hk => ⟨d, v, h3, hk⟩) y' hy').trans ?_
    have h4 := mul_le_mul_of_nonneg_right (sum_lam_le (R := R) n d) (norm_nonneg y)
    linarith
  · rw [norm_zero]
    exact h0

/-! ### Intersections -/

/-- The numbers that tend to `0`. -/
theorem sum_pr_le (n : ℕ) : (∑ p, ‖(R.st n).lv.lev.pr p‖) * R.lam n ≤ (1 / 2) ^ (n + 6) := by
  have h1 := (R.st n).kap
  have h2 := R.lam_pos n
  have h3 : (1 + ∑ p, ‖(R.st n).lv.lev.pr p‖) * R.lam n = R.lam n + (∑ p, ‖(R.st n).lv.lev.pr p‖) * R.lam n := by ring
  change (1 + ∑ p, ‖(R.st n).lv.lev.pr p‖) * R.lam n ≤ _ at h1
  linarith

theorem eq_zero_of_small {v : H} {C : ℝ} {g : ℕ → ℕ} (hg : Tendsto g atTop atTop)
    (h : ∀ᶠ j in atTop, ‖pj e (g j) v‖ ≤ (1 / 2) ^ (g j + 6) * C) : v = 0 := by
  have h1 : Tendsto (fun j => ‖pj e (g j) v‖) atTop (𝓝 ‖v‖) :=
    ((tendsto_io_pj e v).norm.congr fun n => (io e n).norm_map _).comp hg
  have h2 : Tendsto (fun j => (1 / 2 : ℝ) ^ (g j + 6) * C) atTop (𝓝 0) := by
    have h3 := ((tendsto_kap.comp hg).mul_const C)
    rwa [zero_mul] at h3
  have h3 := le_of_tendsto_of_tendsto h1 h2 h
  exact norm_eq_zero.1 (le_antisymm h3 (norm_nonneg v))

/-- `0` and `1` are not ancestors of `a` at large levels. -/
theorem notMem_anc {a : X} (ha : a ∈ Z) (hao : a ≠ o) : ∀ᶠ n in atTop, kbot ∉ AncOf sc.b sc.ν n a := by
  obtain ⟨M, hM⟩ := sc.t4 a ha o sc.o_mem hao
  filter_upwards [eventually_ge_atTop M] with n hn h
  refine Set.disjoint_left.1 (hM n hn) h ⟨0, kbot, ?_, rfl⟩
  change 0 < sc.ν n o kbot
  rw [sc.ν_o, dir_self]
  exact one_pos

theorem notMem_anc' {a : X} (ha : a ∈ Z) (haω : a ≠ ω) : ∀ᶠ n in atTop, ktop ∉ AncOf sc.b sc.ν n a := by
  obtain ⟨M, hM⟩ := sc.t4 a ha ω sc.ω_mem haω
  filter_upwards [eventually_ge_atTop M] with n hn h
  refine Set.disjoint_left.1 (hM n hn) h ⟨0, ktop, ?_, rfl⟩
  change 0 < sc.ν n ω ktop
  rw [sc.ν_ω, dir_self]
  exact one_pos

/-- The sum of the blocks whose rows belong to `K`. -/
noncomputable def rw' (R : Run (sysOf sc mp) Sig ζ) (n : ℕ) (K : Set (KX (sc.V n))) : Submodule ℂ (R.st n).lv.E :=
  bl (R.st n).lv.lev fun p => p.1.1 ∈ K

/-- A vector orthogonal to the rows in `K` is annihilated by the projections of the elements of `K`. -/
theorem sp_eq_zero {n : ℕ} (hn : Even n) {K : Set (KX (sc.V n))} (hK : ktop ∉ K) {r : (R.st n).lv.E}
    (hr : ∀ g ∈ rw' R n K, inner ℂ r g = 0) {k : KX (sc.V n)} (hk : k ∈ K) : sp R n (sgn n) k r = 0 := by
  have hs : sgn n = false := decide_eq_false (not_not.2 hn)
  refine selProj_eq_zero _ fun g hg => hr g fun p hp => hg p ?_
  rw [hs]
  intro h1
  have h2 : p.1.1 ≤ k := h1
  rcases h2 with h2 | h2 | h2
  · exact hp (show p.1.1 ∈ K by rw [h2]; exact hk)
  · exact p.2 (by rw [h2]; exact kbot_le _)
  · exact hK (h2 ▸ hk)

/-- **The rows.** For `v ∈ ℋ_a` and even `n` the projection of `v` to `E_n` is almost in the sum of the rows that are
ancestors of `a`. -/
theorem row_near {n : ℕ} (hn : Even n) {a : X} (hK : ktop ∉ AncOf sc.b sc.ν n a) {v : H} (hv : v ∈ Ha e a) :
    ‖pj e n v - (rw' R n (AncOf sc.b sc.ν n a)).starProjection (pj e n v)‖ ≤ 4 * R.lam n * ‖v‖ := by
  obtain ⟨U, hU⟩ : ∃ U, U = rw' R n (AncOf sc.b sc.ν n a) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = pj e n v - U.starProjection (pj e n v) := ⟨_, rfl⟩
  rw [← hU, ← hr]
  have h1 : r ∈ Uᗮ := hr ▸ Submodule.sub_starProjection_mem_orthogonal _
  have h2 := Phi_near e 0 n a r fun k hk => by
    rw [zero_smul]
    exact sp_eq_zero hn hK (fun g hg => (Submodule.mem_orthogonal' _ _).1 h1 g (hU ▸ hg)) hk
  rw [zero_smul, sub_zero] at h2
  have h3 : (inner ℂ r r : ℂ) = inner ℂ (Phi e a (io e n r)) v := by
    have h4 : (inner ℂ r r : ℂ) = inner ℂ r (pj e n v) := by
      nth_rw 2 [hr]
      rw [inner_sub_right, (Submodule.mem_orthogonal' _ _).1 h1 _ (Submodule.starProjection_apply_mem _ _), sub_zero]
    rw [h4, inner_pj, inner_Phi, (mem_Ha e).1 hv]
  have h4 : ‖r‖ ^ 2 ≤ 4 * R.lam n * ‖r‖ * ‖v‖ := by
    have h5 : ‖(inner ℂ r r : ℂ)‖ = ‖r‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow]
      exact congrArg (· ^ 2) (Complex.norm_of_nonneg (norm_nonneg r))
    rw [← h5, h3]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
  have h0 := R.lam_pos n
  rcases (norm_nonneg r).eq_or_lt with h5 | h5
  · rw [← h5]
    positivity
  · refine le_of_mul_le_mul_right ?_ h5
    rw [sq] at h4
    linarith

/-- **Intersections.** -/
theorem Ha_inf {a b : X} (ha : a ∈ Z) (hb : b ∈ Z) (hab : a ≠ b) (haω : a ≠ ω) (hbω : b ≠ ω) : Ha e a ⊓ Ha e b = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun v ⟨hva, hvb⟩ => ?_
  have hg : Tendsto (fun j : ℕ => 2 * j) atTop atTop := tendsto_atTop_mono (fun j => show j ≤ 2 * j by omega) tendsto_id
  refine eq_zero_of_small e hg (C := 4 * ‖v‖) ?_
  obtain ⟨M, hM⟩ := sc.t4 a ha b hb hab
  filter_upwards [hg.eventually (notMem_anc' ha haω), hg.eventually (notMem_anc' hb hbω), hg.eventually_ge_atTop M]
    with j h1 h2 h3
  have hn : Even (2 * j) := even_two_mul j
  obtain ⟨n, hn'⟩ : ∃ n, n = 2 * j := ⟨_, rfl⟩
  rw [← hn'] at h1 h2 h3 hn ⊢
  have h4 : ∀ p, ‖(R.st n).lv.lev.pr p (pj e n v)‖ ≤ ‖(R.st n).lv.lev.pr p‖ * (4 * R.lam n * ‖v‖) := fun p => by
    have h5 : ∀ {c : X}, ktop ∉ AncOf sc.b sc.ν n c → v ∈ Ha e c → p.1.1 ∉ AncOf sc.b sc.ν n c →
        ‖(R.st n).lv.lev.pr p (pj e n v)‖ ≤ ‖(R.st n).lv.lev.pr p‖ * (4 * R.lam n * ‖v‖) := fun {c} hc1 hc2 hc3 => by
      have h6 : (R.st n).lv.lev.pr p ((rw' R n (AncOf sc.b sc.ν n c)).starProjection (pj e n v)) = 0 :=
        (Submodule.starProjection_apply_mem (rw' R n (AncOf sc.b sc.ν n c)) (pj e n v)) p hc3
      have h7 : (R.st n).lv.lev.pr p (pj e n v) = (R.st n).lv.lev.pr p (pj e n v -
          (rw' R n (AncOf sc.b sc.ν n c)).starProjection (pj e n v)) := by rw [map_sub, h6, sub_zero]
      rw [h7]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (row_near e hn hc1 hc2)
        (norm_nonneg _))
    by_cases h6 : p.1.1 ∈ AncOf sc.b sc.ν n a
    · exact h5 h2 hvb fun h7 => Set.disjoint_left.1 (hM n h3) h6 h7
    · exact h5 h1 hva h6
  have h5 : ‖pj e n v‖ ≤ ∑ p, ‖(R.st n).lv.lev.pr p‖ * (4 * R.lam n * ‖v‖) := by
    nth_rw 1 [← (R.st n).lv.lev.sum_pr_apply (pj e n v)]
    exact norm_sum_le_of_le _ fun p _ => h4 p
  rw [← Finset.sum_mul] at h5
  have h6 := mul_le_mul_of_nonneg_right (sum_pr_le (R := R) n) (show 0 ≤ 4 * ‖v‖ by positivity)
  linarith

/-! ### Sums -/

/-- A vector of a block whose column is not in `K` is fixed by the projections of the elements of `K`. -/
theorem sp_eq_self {n : ℕ} (hn : ¬ Even n) {K : Set (KX (sc.V n))} (hK : kbot ∉ K) {p : Om (KX (sc.V n))}
    (hp : p.1.2 ∉ K)
    {g : (R.st n).lv.E} (hg : (R.st n).lv.lev.pr p g = g) {k : KX (sc.V n)} (hk : k ∈ K) : sp R n (sgn n) k g = g := by
  have hs : sgn n = true := decide_eq_true hn
  refine selProj_of_mem _ (bl_block (i := p) ?_ hg)
  rw [hs]
  intro h1
  have h2 : k ≤ p.1.2 := h1
  rcases h2 with h2 | h2 | h2
  · exact hp (h2 ▸ hk)
  · exact hK (h2 ▸ hk)
  · exact p.2 (h2 ▸ le_ktop _)

/-- **Sums.** -/
theorem Ha_sup {a b : X} (ha : a ∈ Z) (hb : b ∈ Z) (hab : a ≠ b) (hao : a ≠ o) (hbo : b ≠ o) {w : H}
    (hwa : Phi e a w = 0) (hwb : Phi e b w = 0) : w = 0 := by
  have hg : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ 2 * j + 1 by omega) tendsto_id
  refine eq_zero_of_small e hg (C := 4 * ‖w‖) ?_
  obtain ⟨M, hM⟩ := sc.t4 a ha b hb hab
  filter_upwards [hg.eventually (notMem_anc ha hao), hg.eventually (notMem_anc hb hbo), hg.eventually_ge_atTop M]
    with j h1 h2 h3
  have hn : ¬ Even (2 * j + 1) := by
    rw [Nat.not_even_iff_odd]
    exact odd_two_mul_add_one j
  obtain ⟨n, hn'⟩ : ∃ n, n = 2 * j + 1 := ⟨_, rfl⟩
  rw [← hn'] at h1 h2 h3 hn ⊢
  obtain ⟨x, hx⟩ : ∃ x, x = pj e n w := ⟨_, rfl⟩
  have h4 : ∀ p, ∀ g, (R.st n).lv.lev.pr p g = g → ‖(inner ℂ g x : ℂ)‖ ≤ 4 * R.lam n * ‖w‖ * ‖g‖ := fun p g hg => by
    have h5 : ∀ {c : X}, kbot ∉ AncOf sc.b sc.ν n c → Phi e c w = 0 → p.1.2 ∉ AncOf sc.b sc.ν n c →
        ‖(inner ℂ g x : ℂ)‖ ≤ 4 * R.lam n * ‖w‖ * ‖g‖ := fun {c} hc1 hc2 hc3 => by
      have h6 := Phi_near e 1 n c g fun k hk => by
        rw [one_smul]
        exact sp_eq_self hn hc1 hc3 hg hk
      rw [one_smul] at h6
      have h7 : (inner ℂ g x : ℂ) = -inner ℂ (Phi e c (io e n g) - io e n g) w := by
        rw [inner_sub_left, inner_Phi, hc2, inner_zero_right, hx, inner_pj, zero_sub, neg_neg]
      rw [h7, norm_neg]
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right h6 (norm_nonneg w)).trans (le_of_eq ?_))
      ring
    by_cases h6 : p.1.2 ∈ AncOf sc.b sc.ν n a
    · exact h5 h2 hwb fun h7 => Set.disjoint_left.1 (hM n h3) h6 h7
    · exact h5 h1 hwa h6
  have h0 := R.lam_pos n
  have h5 := norm_selProj_le_of (R.st n).lv.lev (s := true) (a := (⊤ : KX (sc.V n))) (x := x) (c := 4 * R.lam n * ‖w‖)
    (by positivity) fun p _ g hg => h4 p g hg
  have h6 : selProj (R.st n).lv.lev true (⊤ : KX (sc.V n)) x = x := sp_top n true x
  rw [h6] at h5
  rw [← hx]
  have h7 := mul_le_mul_of_nonneg_right (R.st n).kap (show 0 ≤ 4 * ‖w‖ by positivity)
  refine h5.trans (le_trans (le_of_eq ?_) h7)
  change _ = (1 + ∑ p, ‖(R.st n).lv.lev.pr p‖) * R.lam n * (4 * ‖w‖)
  ring

/-! ### Dimensions -/

theorem le_d (n : ℕ) : n ≤ (R.st n).lv.d := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact lt_of_le_of_lt ih (R.sp n).dim

/-- A subspace into which all blocks `(1, 0)` can be mapped injectively. -/
theorem not_finiteDimensional_of {M : Submodule ℂ H} (h : ∀ N, ∃ n ≥ N, ∃ (p : Om ((sysOf sc mp).lat n))
    (f : (R.st n).lv.E →ₗ[ℂ] H), (∀ g, f g ∈ M) ∧ ∀ g, (R.st n).lv.lev.pr p g = g → f g = 0 → g = 0) :
    ¬ FiniteDimensional ℂ M := by
  intro hfin
  obtain ⟨n, hn, p, f, hf, hf0⟩ := h (Module.finrank ℂ M + 1)
  let B : Submodule ℂ (R.st n).lv.E := ((R.st n).lv.lev.pr p).toLinearMap.eqLocus LinearMap.id
  let F : B →ₗ[ℂ] M := (f.codRestrict M hf).comp B.subtype
  have hF : Function.Injective F := (injective_iff_map_eq_zero F).2 fun v hv =>
    Subtype.ext (hf0 v v.2 (congrArg Subtype.val hv))
  have h1 := LinearMap.finrank_le_finrank_of_injective hF
  have h2 : (R.st n).lv.d ≤ Module.finrank ℂ B := by
    let g : Fin (R.st n).lv.d → B := fun l => ⟨((R.st n).lv.S ^ (l : ℕ)) ((R.st n).lv.v p), by
      change (R.st n).lv.lev.pr p _ = _
      rw [(R.st n).lv.lev.pr_pow, ite_eq_left rfl]
      rfl⟩
    have h3 : LinearIndependent ℂ g := by
      refine LinearIndependent.of_comp B.subtype ?_
      exact (R.st n).lv.lev.li.comp (fun l : Fin (R.st n).lv.d => (p, l)) fun l l' h4 => congrArg Prod.snd h4
    have h4 := h3.fintype_card_le_finrank
    rwa [Fintype.card_fin] at h4
  have h3 := le_d (R := R) n
  omega

theorem lam_le_eighth (n : ℕ) : 4 * R.lam n ≤ 1 / 2 := by
  have h1 : R.lam n ≤ (1 / 2) ^ (n + 6) := (R.st n).pow
  have h2 : (1 / 2 : ℝ) ^ (n + 6) ≤ (1 / 2) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  norm_num at h2
  linarith

/-- The block `(1, 0)`. -/
def tb (n : ℕ) : Om (KX (sc.V n)) := ⟨(ktop, kbot), fun h => by
  rcases h with h | h | h
  · exact kbot_ne_ktop h.symm
  · exact kbot_ne_ktop h.symm
  · exact kbot_ne_ktop h⟩

/-- **The dimension.** -/
theorem not_finiteDimensional_Ha {a : X} (ha : a ∈ Z) (hao : a ≠ o) : ¬ FiniteDimensional ℂ (Ha e a) := by
  refine not_finiteDimensional_of (R := R) fun N => ?_
  obtain ⟨M, hM⟩ := (notMem_anc (sc := sc) ha hao).exists_forall_of_atTop
  obtain ⟨n, hn1, hn⟩ : ∃ n ≥ max M N, ¬ Even n := ⟨2 * max M N + 1, by omega, by
    rw [Nat.not_even_iff_odd]
    exact odd_two_mul_add_one _⟩
  have hK := hM n ((le_max_left _ _).trans hn1)
  refine ⟨n, (le_max_right _ _).trans hn1, tb n, (Phi e a).toLinearMap.comp (io e n).toLinearMap,
    fun g => Phi_mem_Ha e ha _, fun g hg h0 => ?_⟩
  have h1 := Phi_near e 1 n a g fun k hk => by
    rw [one_smul]
    exact sp_eq_self hn hK (p := tb n) hK hg hk
  have h2 : Phi e a (io e n g) = 0 := h0
  rw [h2, one_smul, zero_sub, norm_neg, (io e n).norm_map] at h1
  have h3 := mul_le_mul_of_nonneg_right (lam_le_eighth (R := R) n) (norm_nonneg g)
  exact norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg g))

/-- **The codimension.** -/
theorem not_finiteDimensional_Ha_orth {a : X} (ha : a ∈ Z) (haω : a ≠ ω) : ¬ FiniteDimensional ℂ ↥((Ha e a)ᗮ) := by
  refine not_finiteDimensional_of (R := R) fun N => ?_
  obtain ⟨M, hM⟩ := (notMem_anc' (sc := sc) ha haω).exists_forall_of_atTop
  obtain ⟨n, hn1, hn⟩ : ∃ n ≥ max M N, Even n := ⟨2 * max M N, by omega, even_two_mul _⟩
  have hK := hM n ((le_max_left _ _).trans hn1)
  obtain ⟨U, hU⟩ : ∃ U, U = rw' R n (AncOf sc.b sc.ν n a) := ⟨_, rfl⟩
  refine ⟨n, (le_max_right _ _).trans hn1, tb n, ((1 - Phi e a : H →L[ℂ] H).toLinearMap.comp (io e n).toLinearMap).comp
    (1 - U.starProjection : (R.st n).lv.E →L[ℂ] (R.st n).lv.E).toLinearMap, fun g => ?_, fun g hg h0 => ?_⟩
  · refine (mem_Ha_orth e ha).2 ?_
    change Phi e a (io e n (g - U.starProjection g) - Phi e a (io e n (g - U.starProjection g))) = 0
    rw [map_sub (Phi e a), (mem_Ha e).1 (Phi_mem_Ha e ha _), sub_self]
  · obtain ⟨r, hr⟩ : ∃ r, r = g - U.starProjection g := ⟨_, rfl⟩
    have h1 : io e n r - Phi e a (io e n r) = 0 := by
      rw [hr]
      exact h0
    have h2 : r ∈ Uᗮ := hr ▸ Submodule.sub_starProjection_mem_orthogonal _
    have h3 := Phi_near e 0 n a r fun k hk => by
      rw [zero_smul]
      exact sp_eq_zero hn hK (fun g hg => (Submodule.mem_orthogonal' _ _).1 h2 g (hU ▸ hg)) hk
    rw [zero_smul, sub_zero, ← sub_eq_zero.1 h1, (io e n).norm_map] at h3
    have h4 := mul_le_mul_of_nonneg_right (lam_le_eighth (R := R) n) (norm_nonneg r)
    have h5 : r = 0 := norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg r))
    have h6 : g = U.starProjection g := sub_eq_zero.1 (hr ▸ h5)
    have h7 : (R.st n).lv.lev.pr (tb n) (U.starProjection g) = 0 := by
      have h8 : U.starProjection g ∈ rw' R n (AncOf sc.b sc.ν n a) := hU ▸ Submodule.starProjection_apply_mem _ _
      exact h8 (tb n) hK
    rw [← hg, h6, h7]

end Sub

end FinInv.Space
