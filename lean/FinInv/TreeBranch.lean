import FinInv.TreeWait

/-!
# An infinite branch gives an invariant subspace

The notation is that of `FinInv/TreeLaw.lean` and `FinInv/GenRun.lean`. This belongs to T. S. Tomar, "Operators with
invariant subspaces do not form a Borel set", Section 6. Let `z_0, z_1, …` be an infinite branch of `S`.

* `ZB S z`: the branch as an assumption. The nodes `z_k` are good, `z_k < z_{k+1}`, and `rn z_k z_l = z_k` for `k ≤ l`.
* `qb k`: the projection of the label `(z_k, false)` at the time `z_k`, when the node `z_k` is born. `qb_near`: the
  compression of `qb l`, `l > k`, to `E_{z_k}` is close to `qb k`, since `(z_k, false)` is the only ancestor.
* `cauchy_qb`: so `qb k x` converges for every `x`. The limit `P` is an orthogonal projection, and its range is
  invariant under `fT S`.
* `hasInv_of_branch`: the range is different from `0` and `ℓ²`. A vector in the block `((z_k, false), 0)` is fixed by
  `qb k`, and a vector in `E_{z_k}` that is orthogonal to the upper space of `(z_k, false)` is annihilated by it. Such
  a vector `≠ 0` exists, since the block `(1, (z_k, false))` is not contained in the upper space.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Tree

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Gen Classical Polynomial Filter Topology

/-- An infinite branch. -/
structure ZB (S : ℕ → Bool) (z : ℕ → ℕ) : Prop where
  zero : z 0 = 0
  succ : ∀ k, ∃ i, z (k + 1) = Nat.pair (z k) i + 1
  mem : ∀ k, S (z k) = true

section Branch

variable {S : ℕ → Bool} {z : ℕ → ℕ} (hz : ZB S z)
include hz

theorem ZB.par (k : ℕ) : par (z (k + 1)) = z k := by
  obtain ⟨i, hi⟩ := hz.succ k
  rw [hi, par_pair]

theorem ZB.lt (k : ℕ) : z k < z (k + 1) := by
  obtain ⟨i, hi⟩ := hz.succ k
  rw [hi]
  exact Nat.lt_succ_of_le (Nat.left_le_pair _ _)

theorem ZB.strictMono : StrictMono z := strictMono_nat_of_lt_succ hz.lt

theorem ZB.good (k : ℕ) : Good S (z k) := by
  induction k with
  | zero =>
    have h1 : ∀ j, Tree.par^[j] 0 = 0 := fun j => Nat.le_zero.1 (iterate_par_le j 0)
    intro j
    rw [hz.zero, h1, ← hz.zero]
    exact hz.mem 0
  | succ k ih =>
    intro j
    cases j with
    | zero => exact hz.mem (k + 1)
    | succ j =>
      rw [Function.iterate_succ_apply, hz.par]
      exact ih j

theorem ZB.rn {k l : ℕ} (h : k ≤ l) : rn (z k) (z l) = z k := by
  induction l, h using Nat.le_induction with
  | base => exact rn_of_le le_rfl
  | succ l h ih =>
    rw [rn_of_lt (lt_of_le_of_lt (hz.strictMono.monotone h) (hz.lt l)), hz.par, ih]

omit hz in
/-- The projection of the node `z_k` at its birth. -/
noncomputable def qb (S : ℕ → Bool) (z : ℕ → ℕ) (k : ℕ) : ell2 →L[ℂ] ell2 :=
  pp (eg S) (z k) (lab S (z k) (z k) le_rfl false)

omit hz in
/-- The same projection as an operator on `E_{z_k}`. -/
noncomputable def qs (S : ℕ → Bool) (z : ℕ → ℕ) (k : ℕ) : ((gt S).lv (z k)).E →L[ℂ] ((gt S).lv (z k)).E :=
  sp (gt S) (z k) (sgn (z k)) (lab S (z k) (z k) le_rfl false)

omit hz in
theorem qb_io (k : ℕ) (x : ((gt S).lv (z k)).E) : qb S z k (io (eg S) (z k) x) = io (eg S) (z k) (qs S z k x) := by
  unfold qb qs
  rw [pp_apply, pj_io]

omit hz in
theorem norm_qb_le (k : ℕ) (x : ell2) : ‖qb S z k x‖ ≤ ‖x‖ := norm_pp_le (eg S) _ _ x

omit hz in
theorem qb_idem (k : ℕ) (x : ell2) : qb S z k (qb S z k x) = qb S z k x := pp_idem (eg S) _ _ x

omit hz in
theorem inner_qb (k : ℕ) (x y : ell2) : inner ℂ (qb S z k x) y = (inner ℂ x (qb S z k y) : ℂ) := inner_pp (eg S) _ _ x y

/-- **The compression** to the level of an earlier node. -/
theorem qb_near {k l : ℕ} (h : k ≤ l) (x y : ((gt S).lv (z k)).E) :
    ‖(inner ℂ (io (eg S) (z k) y) (qb S z l (io (eg S) (z k) x)) : ℂ) -
      inner ℂ (io (eg S) (z k) y) (qb S z k (io (eg S) (z k) x))‖ ≤ 4 * (gt S).lam (z k) * ‖x‖ * ‖y‖ := by
  rcases h.eq_or_lt with rfl | h
  · rw [sub_self, norm_zero]
    have := (gt S).lam_pos (z k)
    positivity
  · rw [qb_io, (io (eg S) (z k)).inner_map_map]
    exact comp_born S (hz.strictMono h) le_rfl false x y (hz.good l) (hz.rn h.le)

omit hz in
theorem norm_sq_qb (k : ℕ) (x : ell2) : ‖qb S z k x‖ ^ 2 = (inner ℂ (qb S z k x) (qb S z k x) : ℂ).re := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The differences. -/
theorem norm_sq_sub_qb {k l : ℕ} (h : k ≤ l) (x : ((gt S).lv (z k)).E) :
    ‖qb S z l (io (eg S) (z k) x) - qb S z k (io (eg S) (z k) x)‖ ^ 2 ≤
      ‖qb S z l (io (eg S) (z k) x)‖ ^ 2 - ‖qb S z k (io (eg S) (z k) x)‖ ^ 2 + 8 * (gt S).lam (z k) * ‖x‖ ^ 2 := by
  have h1 := qb_near hz h x (qs S z k x)
  rw [← qb_io] at h1
  have h2 : (inner ℂ (qb S z k (io (eg S) (z k) x)) (qb S z k (io (eg S) (z k) x)) : ℂ).re =
      ‖qb S z k (io (eg S) (z k) x)‖ ^ 2 := (norm_sq_qb k _).symm
  have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
  rw [Complex.sub_re, h2] at h3
  have h4 : ‖qs S z k x‖ ≤ ‖x‖ := norm_sp_le _ _ _ _
  have hl := (gt S).lam_pos (z k)
  have h5 : 4 * (gt S).lam (z k) * ‖x‖ * ‖qs S z k x‖ ≤ 4 * (gt S).lam (z k) * ‖x‖ ^ 2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have h6 := norm_sub_sq (𝕜 := ℂ) (qb S z l (io (eg S) (z k) x)) (qb S z k (io (eg S) (z k) x))
  have h7 : RCLike.re (inner ℂ (qb S z l (io (eg S) (z k) x)) (qb S z k (io (eg S) (z k) x)) : ℂ) =
      (inner ℂ (qb S z k (io (eg S) (z k) x)) (qb S z l (io (eg S) (z k) x)) : ℂ).re := by
    rw [← inner_conj_symm]
    exact Complex.conj_re _
  rw [h7] at h6
  linarith

theorem tendsto_lam_z : Tendsto (fun k => (gt S).lam (z k)) atTop (𝓝 0) :=
  (gt S).tendsto_lam.comp hz.strictMono.tendsto_atTop

/-- **Convergence.** -/
theorem cauchy_qb (w : ell2) : CauchySeq fun k => qb S z k w := by
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨m, -, x, hx⟩ := exists_near (eg S) w (show 0 < ε / 4 by linarith) 0
  obtain ⟨W, hW⟩ : ∃ W, W = io (eg S) m x := ⟨_, rfl⟩
  have h1 : ∀ n N, m ≤ n → n ≤ N → ‖qb S z N W - qb S z n W‖ ^ 2 ≤
      ‖qb S z N W‖ ^ 2 - ‖qb S z n W‖ ^ 2 + 8 * (gt S).lam (z n) * ‖W‖ ^ 2 := fun n N hn hN => by
    obtain ⟨x', hx'⟩ := exists_lift (eg S) (hn.trans hz.strictMono.le_apply) x
    have h2 := norm_sq_sub_qb hz hN x'
    have h3 : ‖x'‖ = ‖W‖ := by rw [hW, ← hx', (io (eg S) (z n)).norm_map]
    rwa [hx', ← hW, h3] at h2
  have hc : Tendsto (fun n => 8 * (gt S).lam (z n) * ‖W‖ ^ 2) atTop (𝓝 0) := by
    have h2 := ((tendsto_lam_z hz).const_mul 8).mul_const (‖W‖ ^ 2)
    rwa [mul_zero, zero_mul] at h2
  have hδ : 0 < (ε / 4) ^ 2 / 2 := by positivity
  obtain ⟨M, hM, h2⟩ := FinInv.Space.almost_mono (a := fun n => ‖qb S z n W‖ ^ 2) (m := m) (B := ‖W‖ ^ 2)
    (fun n => pow_le_pow_left₀ (norm_nonneg _) (norm_qb_le n W) 2)
    (fun n N hn hN => by linarith [h1 n N hn hN, sq_nonneg ‖qb S z N W - qb S z n W‖]) hc hδ
  obtain ⟨M', hM'⟩ := (hc.eventually_lt_const hδ).exists_forall_of_atTop
  refine ⟨max M M', fun N hN => ?_⟩
  have h3 := h1 _ N (hM.trans (le_max_left M M')) hN
  have h4 := h2 _ N (le_max_left M M') hN
  have h5 := hM' _ (le_max_right M M')
  have h6 : ‖qb S z N W - qb S z (max M M') W‖ < ε / 4 := by
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 ?_
    linarith
  have h7 : ∀ n, dist (qb S z n w) (qb S z n W) < ε / 4 := fun n => by
    rw [dist_eq_norm, ← map_sub]
    refine (norm_qb_le n _).trans_lt ?_
    rw [norm_sub_rev, hW]
    exact hx
  have h8 := dist_triangle4 (qb S z N w) (qb S z N W) (qb S z (max M M') W) (qb S z (max M M') w)
  rw [dist_comm (qb S z (max M M') W), dist_eq_norm (qb S z N W)] at h8
  linarith [h7 N, h7 (max M M')]

theorem exists_lim : ∃ P : ell2 →L[ℂ] ell2, ∀ w, Tendsto (fun k => qb S z k w) atTop (𝓝 (P w)) := by
  choose g hg using fun w => cauchySeq_tendsto_of_complete (cauchy_qb hz w)
  exact ⟨continuousLinearMapOfTendsto (fun k => qb S z k) (f := g) (tendsto_pi_nhds.2 hg), hg⟩

omit hz in
theorem tendsto_qb_of {P : ell2 →L[ℂ] ell2} (hP : ∀ w, Tendsto (fun k => qb S z k w) atTop (𝓝 (P w))) {x : ℕ → ell2}
    {y : ell2} (h : Tendsto x atTop (𝓝 y)) : Tendsto (fun k => qb S z k (x k)) atTop (𝓝 (P y)) := by
  have h1 : Tendsto (fun k => qb S z k (x k - y)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => norm_qb_le k _) (tendsto_iff_norm_sub_tendsto_zero.1 h)
  have h2 := h1.add (hP y)
  rw [zero_add] at h2
  refine h2.congr fun k => ?_
  rw [map_sub, sub_add_cancel]

/-- **Invariance.** -/
theorem lim_inv {P : ell2 →L[ℂ] ell2} (hP : ∀ w, Tendsto (fun k => qb S z k w) atTop (𝓝 (P w))) {x : ell2}
    (hx : P x = x) : P (fT S x) = fT S x := by
  have h1 : Tendsto (fun k => qb S z k x) atTop (𝓝 x) := by
    have h2 := hP x
    rwa [hx] at h2
  have hst : Tendsto (fun k => (eg S).st (z k)) atTop (𝓝 (fT S)) :=
    (eg S).tendsto_T.comp hz.strictMono.tendsto_atTop
  have h2 : Tendsto (fun k => (eg S).st (z k) (qb S z k x)) atTop (𝓝 (fT S x)) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := ell2) (F := ell2)).continuous.tendsto (fT S, x)).comp
      (hst.prodMk_nhds h1)
  refine tendsto_nhds_unique (tendsto_qb_of hP h2) (h2.congr fun k => ?_)
  obtain ⟨y, hy⟩ : ∃ y, y = pj (eg S) (z k) x := ⟨_, rfl⟩
  have h3 : qb S z k x = io (eg S) (z k) (qs S z k y) := by rw [hy]; rfl
  have h4 : (eg S).st (z k) (io (eg S) (z k) (qs S z k y)) = io (eg S) (z k) (((gt S).lv (z k)).S (qs S z k y)) :=
    (eg S).st_self (z k) _
  rw [h3, h4, qb_io]
  exact congrArg _ (sp_S (R := gt S) (z k) (sgn (z k)) _ y).symm

/-- The quadratic form of the limit on a level. -/
theorem lim_near {P : ell2 →L[ℂ] ell2} (hP : ∀ w, Tendsto (fun k => qb S z k w) atTop (𝓝 (P w))) (k : ℕ)
    (x : ((gt S).lv (z k)).E) : ‖(inner ℂ (io (eg S) (z k) x) (P (io (eg S) (z k) x)) : ℂ) -
      inner ℂ x (qs S z k x)‖ ≤ 1 / 2 * ‖x‖ ^ 2 := by
  have h1 : ∀ᶠ l in atTop, ‖(inner ℂ (io (eg S) (z k) x) (qb S z l (io (eg S) (z k) x)) : ℂ) -
      inner ℂ x (qs S z k x)‖ ≤ 1 / 2 * ‖x‖ ^ 2 := by
    filter_upwards [eventually_ge_atTop k] with l hl
    have h2 := qb_near hz hl x x
    rw [qb_io, (io (eg S) (z k)).inner_map_map] at h2
    refine h2.trans ?_
    have h3 : (gt S).lam (z k) ≤ (1 / 2) ^ (z k + 6) := (gt S).pow (z k)
    have h4 : (1 / 2 : ℝ) ^ (z k + 6) ≤ (1 / 2) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at h4
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  exact le_of_tendsto (((tendsto_const_nhds.inner (hP _)).sub_const _).norm) h1

omit hz in
/-- The generator of a block is not `0`. -/
theorem vec_ne {R : GT {0}} (n : ℕ) (p : Om (R.P n)) : (R.lv n).v p ≠ 0 := by
  have h := (R.lv n).lev.li.ne_zero (p, ⟨0, (R.lv n).lev.pos⟩)
  rwa [show ((R.lv n).S ^ (((p, (⟨0, (R.lv n).lev.pos⟩ : Fin (R.lv n).d)) : _ × Fin (R.lv n).d).2 : ℕ)) = 1 from
    pow_zero _] at h

omit hz in
/-- A vector that is orthogonal to the upper space of an element different from `1`. -/
theorem exists_orth {R : GT {0}} (n : ℕ) {a : R.P n} (ha : a ≠ ⊤) : ∃ x : (R.lv n).E, x ≠ 0 ∧
    ∀ g ∈ bl (R.lv n).lev (Sel true a), inner ℂ x g = (0 : ℂ) := by
  let p : Om (R.P n) := ⟨(⊤, a), fun h => ha (top_le_iff.1 h)⟩
  have h1 : (R.lv n).v p ∉ bl (R.lv n).lev (Sel true a) := fun h => by
    have h2 := h p fun h3 => h3 (le_refl a)
    rw [(R.lv n).lev.pr_v, ite_eq_left rfl] at h2
    exact vec_ne n p h2
  refine ⟨(R.lv n).v p - (bl (R.lv n).lev (Sel true a)).starProjection ((R.lv n).v p), fun h => h1 ?_, fun g hg => ?_⟩
  · rw [sub_eq_zero.1 h]
    exact Submodule.starProjection_apply_mem _ _
  · exact Submodule.inner_left_of_mem_orthogonal hg (Submodule.sub_starProjection_mem_orthogonal _)

/-- **The invariant subspace** of an infinite branch. -/
theorem hasInv_of_branch : fT S ∈ HasInv := by
  obtain ⟨P, hP⟩ := exists_lim hz
  have hidem : ∀ x, P (P x) = P x := fun x => by
    refine tendsto_nhds_unique (tendsto_qb_of hP (hP x)) ((hP x).congr fun k => ?_)
    exact (qb_idem k x).symm
  let M : Submodule ℂ ell2 := P.toLinearMap.eqLocus LinearMap.id
  have hM : ∀ x, x ∈ M ↔ P x = x := fun x => Iff.rfl
  refine ⟨M, ⟨isClosed_eq P.continuous continuous_id, fun x hx => lim_inv hz hP hx⟩, fun h => ?_, fun h => ?_⟩
  · -- a vector of the block `((z_0, false), 0)`
    obtain ⟨a, ha⟩ : ∃ a, a = lab S (z 0) (z 0) le_rfl false := ⟨_, rfl⟩
    have hab : a ≠ ⊥ := fun h1 => FinInv.CompLat.kin_ne_kbot _ (ha.symm.trans h1)
    obtain ⟨x, hx⟩ : ∃ x, x = ((gt S).lv (z 0)).v ⟨(a, ⊥), fun h1 => hab (le_bot_iff.1 h1)⟩ := ⟨_, rfl⟩
    have hx0 : x ≠ 0 := hx ▸ vec_ne (R := gt S) (z 0) _
    have h1 : qs S z 0 x = x := by
      refine selProj_of_mem _ (lower_le_sel _ _ _ fun p hp => ?_)
      rw [hx, IsLevel.pr_v, ite_eq_right]
      rintro rfl
      exact hp (by rw [← ha]; exact le_refl a)
    have h2 := lim_near hz hP 0 x
    have h3 : P (io (eg S) (z 0) x) = 0 := (Submodule.mem_bot ℂ).1 (h ▸ (hM _).2 (hidem _))
    rw [h3, inner_zero_right, zero_sub, norm_neg, h1, inner_self_eq_norm_sq_to_K, norm_pow] at h2
    have h4 : ‖((‖x‖ : ℝ) : ℂ)‖ = ‖x‖ := Complex.norm_of_nonneg (norm_nonneg x)
    have h5 : ‖x‖ ^ 2 ≤ 1 / 2 * ‖x‖ ^ 2 := (le_of_eq (congrArg (· ^ 2) h4).symm).trans h2
    have h6 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx0) 2
    linarith
  · -- a vector that is orthogonal to the upper space
    have hat : lab S (z 0) (z 0) le_rfl false ≠ ⊤ := FinInv.CompLat.kin_ne_ktop _
    obtain ⟨x, hx0, hx⟩ := exists_orth (R := gt S) (z 0) hat
    have h1 : qs S z 0 x = 0 := selProj_eq_zero _ fun g hg => hx g (sel_le_upper _ _ _ hg)
    have h2 := lim_near hz hP 0 x
    have h3 : P (io (eg S) (z 0) x) = io (eg S) (z 0) x := (hM _).1 (h ▸ Submodule.mem_top)
    rw [h3, h1, inner_zero_right, sub_zero, inner_self_eq_norm_sq_to_K, norm_pow] at h2
    have h4 : ‖((‖io (eg S) (z 0) x‖ : ℝ) : ℂ)‖ = ‖x‖ :=
      (Complex.norm_of_nonneg (norm_nonneg _)).trans ((io (eg S) (z 0)).norm_map x)
    have h5 : ‖x‖ ^ 2 ≤ 1 / 2 * ‖x‖ ^ 2 := (le_of_eq (congrArg (· ^ 2) h4).symm).trans h2
    have h6 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx0) 2
    linarith

end Branch

end FinInv.Tree
