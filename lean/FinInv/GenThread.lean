import FinInv.GenPush
import FinInv.CompLatMain

/-!
# Elements that are eventually fixed

The notation is that of `FinInv/GenRun.lean` and `FinInv/GenPush.lean`. A *thread* is a sequence of labels `a_n ∈ P_n`
such that `φ_α(a_{n+1}) = a_n` for all maps of the step, for all large `n`. This file shows that a thread gives a
closed invariant subspace. The proofs follow `FinInv/CompLatProj.lean` and `FinInv/CompLatClus.lean`.

* `Thr R`: a thread. `rate`: the projections of the labels `a_n` form a Cauchy sequence, with an explicit bound.
* `Pt e θ`: the limit, an orthogonal projection. `rate_lim`: the bound for the limit. `Ht e θ`: its range.
  `Ht_mem_Lat`: it is a closed invariant subspace of the limit operator.
* `near_fix`, `near_ann`: if `v ∈ Ht θ`, then the projection of `v` to `E_n` is close to the space of `a_n`; if `w` is
  orthogonal to `Ht θ`, then the projection of `w` to `E_n` is almost orthogonal to it.
* `Pt_mono`, `Ht_mono`: if `a_n ≤ b_n` for all large `n`, then the space of `a` is contained in the space of `b`.
  `Ht_inf`: if `c_n = a_n ∧ b_n` for all large `n`, then a vector in the spaces of `a` and `b` belongs to the space of
  `c`. `Pt_sup`: if `c_n = a_n ∨ b_n` for all large `n`, then a vector that is orthogonal to the spaces of `a` and `b`
  is orthogonal to the space of `c`.
* `infinite_dim`: if `a_n < b_n` for all large `n`, and if the dimension of the blocks of `E_n` is at least `n`, then
  the orthogonal complement of the space of `a` in the space of `b` has infinite dimension.
-/

set_option linter.unusedSectionVars false

namespace FinInv.FinHt

open Filter Topology FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Gen ISP ISP.Base41 Classical Polynomial

/-- A sequence of labels that is eventually fixed by all maps. -/
structure Thr {Sig : Set ℂ} (R : GT Sig) where
  /-- The first level. -/
  t : ℕ
  /-- The labels. -/
  a : ∀ n, R.P n
  fix : ∀ n ≥ t, ∀ α, R.φ n α (a (n + 1)) = a n

variable {Sig : Set ℂ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : GT Sig}
  (e : Emt R.tw H)

theorem cm_thr (θ : Thr R) {n : ℕ} (hn : θ.t ≤ n) (d : ℕ) : ∀ c, GT.cm R n d c (θ.a (n + d)) = θ.a n := by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih =>
    intro c
    change GT.cm R n d (Prod.snd (show (Bool × R.A (n + d)) × GT.Cp R n d from c)) (R.φ (n + d) _ (θ.a (n + d + 1))) = _
    rw [θ.fix (n + d) (by omega)]
    exact ih _

/-- The error at the level `n`. -/
noncomputable def er (n : ℕ) (x : H) : ℝ := rs e n x + 4 * R.lam n * ‖x‖

theorem er_nonneg (n : ℕ) (x : H) : 0 ≤ er e n x :=
  add_nonneg (rs_nonneg e n x) (mul_nonneg (by linarith [R.lam_pos n]) (norm_nonneg x))

theorem tendsto_er (x : H) : Tendsto (fun n => er e n x) atTop (𝓝 0) := by
  have h1 := (tendsto_rs e x).add ((R.tendsto_lam.const_mul 4).mul_const ‖x‖)
  rwa [mul_zero, zero_mul, add_zero] at h1

/-- **The rate.** -/
theorem rate (θ : Thr R) {n m : ℕ} (hn : θ.t ≤ n) (hm : n ≤ m) (x : H) :
    ‖pp e m (θ.a m) x - pp e n (θ.a n) x‖ ≤ er e n x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨z, hz⟩ : ∃ z, z = pj e n x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = (((√(Fintype.card (GT.Cp R n d)) : ℝ) : ℂ)⁻¹) := ⟨_, rfl⟩
  have hj : ∀ y : (R.lv n).E, io e (n + d) (jl R n d fun _ => t • y) = io e n y := fun y => by
    rw [ht]
    exact io_jl n e y d
  have h1 := sp_jl (R := R) n d (θ.a (n + d)) fun _ => t • z
  simp only [cm_thr θ hn d, map_smul] at h1
  have h2 : ‖jl R n d fun _ => t • z‖ = ‖z‖ := by rw [← (io e (n + d)).norm_map, hj, (io e n).norm_map]
  rw [h2, ← (io e (n + d)).norm_map, map_sub, hj] at h1
  have h3 : pp e (n + d) (θ.a (n + d)) (io e n z) =
      io e (n + d) (sp R (n + d) (sgn (n + d)) (θ.a (n + d)) (jl R n d fun _ => t • z)) := by
    rw [← hj z, pp_apply, pj_io]
  have h4 : pp e n (θ.a n) x = io e n (sp R n (sgn n) (θ.a n) z) := by rw [hz]; rfl
  have h5 : pp e (n + d) (θ.a (n + d)) x - pp e n (θ.a n) x = pp e (n + d) (θ.a (n + d)) (x - io e n z) +
      (pp e (n + d) (θ.a (n + d)) (io e n z) - pp e n (θ.a n) x) := by
    rw [map_sub]
    abel
  rw [h5, h3, h4]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h1.trans ?_))
  · refine (norm_pp_le e _ _ _).trans (le_of_eq ?_)
    rw [hz]
    rfl
  · exact mul_le_mul_of_nonneg_left (hz ▸ norm_pj_le e n x) (by linarith [R.lam_pos n])

theorem exists_Pt (θ : Thr R) : ∃ P : H →L[ℂ] H, ∀ x, Tendsto (fun n => pp e n (θ.a n) x) atTop (𝓝 (P x)) := by
  have h1 : ∀ x, CauchySeq fun n => pp e n (θ.a n) x := fun x => by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨n, h2, h3⟩ := (((tendsto_er e x).eventually_lt_const hε).and (eventually_ge_atTop θ.t)).exists
    exact ⟨n, fun m hm => by
      rw [dist_eq_norm]
      exact (rate e θ h3 hm x).trans_lt h2⟩
  choose f hf using fun x => cauchySeq_tendsto_of_complete (h1 x)
  exact ⟨continuousLinearMapOfTendsto (fun n => pp e n (θ.a n)) (f := f) (tendsto_pi_nhds.2 hf), hf⟩

/-- **The projection of a thread.** -/
noncomputable def Pt (θ : Thr R) : H →L[ℂ] H := (exists_Pt e θ).choose

theorem tendsto_Pt (θ : Thr R) (x : H) : Tendsto (fun n => pp e n (θ.a n) x) atTop (𝓝 (Pt e θ x)) :=
  (exists_Pt e θ).choose_spec x

theorem rate_lim (θ : Thr R) {n : ℕ} (hn : θ.t ≤ n) (x : H) : ‖Pt e θ x - pp e n (θ.a n) x‖ ≤ er e n x := by
  refine le_of_tendsto ((tendsto_Pt e θ x).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact rate e θ hn hm x

theorem rs_io (n : ℕ) (y : (R.lv n).E) : rs e n (io e n y) = 0 := by
  unfold rs
  rw [pj_io, sub_self, norm_zero]

theorem rate_io (θ : Thr R) {n : ℕ} (hn : θ.t ≤ n) (y : (R.lv n).E) :
    ‖Pt e θ (io e n y) - io e n (sp R n (sgn n) (θ.a n) y)‖ ≤ 4 * R.lam n * ‖y‖ := by
  have h1 := rate_lim e θ hn (io e n y)
  unfold er at h1
  rw [rs_io, zero_add, (io e n).norm_map, pp_apply, pj_io] at h1
  exact h1

theorem norm_Pt_le (θ : Thr R) (x : H) : ‖Pt e θ x‖ ≤ ‖x‖ :=
  le_of_tendsto (tendsto_Pt e θ x).norm (Eventually.of_forall fun n => norm_pp_le e n _ x)

theorem inner_Pt (θ : Thr R) (x y : H) : inner ℂ (Pt e θ x) y = (inner ℂ x (Pt e θ y) : ℂ) :=
  tendsto_nhds_unique ((tendsto_Pt e θ x).inner tendsto_const_nhds)
    (((tendsto_const_nhds (x := x)).inner (tendsto_Pt e θ y)).congr fun n => (inner_pp e n _ x y).symm)

theorem Pt_of_tendsto (θ : Thr R) {x : ℕ → H} {y : H} (h : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => pp e n (θ.a n) (x n)) atTop (𝓝 (Pt e θ y)) := by
  have h1 : Tendsto (fun n => pp e n (θ.a n) (x n - y)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => norm_pp_le e n _ _) (tendsto_iff_norm_sub_tendsto_zero.1 h)
  have h2 := h1.add (tendsto_Pt e θ y)
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  rw [map_sub, sub_add_cancel]

/-- Threads with `a_n ≤ b_n`. -/
theorem Pt_mono {θ η : Thr R} (h : ∀ᶠ n in atTop, θ.a n ≤ η.a n) (x : H) : Pt e η (Pt e θ x) = Pt e θ x := by
  refine tendsto_nhds_unique (Pt_of_tendsto e η (tendsto_Pt e θ x)) ((tendsto_Pt e θ x).congr' ?_)
  filter_upwards [h] with n hn
  rw [pp_apply, pp_apply, pj_io]
  exact congrArg _ (selProj_selProj _ (sel_mono _ _ hn) _).symm

theorem Pt_idem (θ : Thr R) (x : H) : Pt e θ (Pt e θ x) = Pt e θ x :=
  Pt_mono e (Eventually.of_forall fun _ => le_rfl) x

theorem Pt_bot {θ : Thr R} (h : ∀ᶠ n in atTop, θ.a n = ⊥) (x : H) : Pt e θ x = 0 := by
  refine tendsto_nhds_unique (tendsto_Pt e θ x) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with n hn
  rw [hn, pp_apply, sp_bot, map_zero]

theorem Pt_top {θ : Thr R} (h : ∀ᶠ n in atTop, θ.a n = ⊤) (x : H) : Pt e θ x = x := by
  refine tendsto_nhds_unique (tendsto_Pt e θ x) ((tendsto_io_pj e x).congr' ?_)
  filter_upwards [h] with n hn
  rw [hn, pp_apply, sp_top]

/-! ### The subspace -/

/-- **The subspace of a thread.** -/
noncomputable def Ht (θ : Thr R) : Submodule ℂ H := (Pt e θ).toLinearMap.eqLocus LinearMap.id

theorem mem_Ht {θ : Thr R} {x : H} : x ∈ Ht e θ ↔ Pt e θ x = x := Iff.rfl

theorem Pt_mem (θ : Thr R) (x : H) : Pt e θ x ∈ Ht e θ := Pt_idem e θ x

theorem isClosed_Ht (θ : Thr R) : IsClosed (Ht e θ : Set H) := isClosed_eq (Pt e θ).continuous continuous_id

theorem mem_Ht_orth {θ : Thr R} {x : H} : x ∈ (Ht e θ)ᗮ ↔ Pt e θ x = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    have h1 := h _ (Pt_mem e θ x)
    rw [← Pt_idem, inner_Pt] at h1
    exact inner_self_eq_zero.1 h1
  · intro h u hu
    rw [← (mem_Ht e).1 hu, inner_Pt, h, inner_zero_right]

theorem Ht_mono {θ η : Thr R} (h : ∀ᶠ n in atTop, θ.a n ≤ η.a n) : Ht e θ ≤ Ht e η := fun x hx => by
  have h1 := Pt_mono e h x
  rw [(mem_Ht e).1 hx] at h1
  exact h1

/-- **Invariance.** -/
theorem Ht_mem_Lat (θ : Thr R) : Ht e θ ∈ Lat e.T := by
  refine ⟨isClosed_Ht e θ, fun x hx => ?_⟩
  have h1 : Tendsto (fun n => pp e n (θ.a n) x) atTop (𝓝 x) := by
    have h2 := tendsto_Pt e θ x
    rwa [(mem_Ht e).1 hx] at h2
  have h2 : Tendsto (fun n => e.st n (pp e n (θ.a n) x)) atTop (𝓝 (e.T x)) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := H) (F := H)).continuous.tendsto (e.T, x)).comp
      (e.tendsto_T.prodMk_nhds h1)
  refine tendsto_nhds_unique (Pt_of_tendsto e θ h2) (h2.congr fun n => ?_)
  have h4 : e.st n (pp e n (θ.a n) x) = io e n ((R.lv n).S (sp R n (sgn n) (θ.a n) (pj e n x))) := e.st_self n _
  rw [h4, pp_apply, pj_io, sp_S]

/-! ### Vectors that are fixed or annihilated -/

/-- The projection of a fixed vector to `E_n`. -/
theorem near_fix {θ : Thr R} {n : ℕ} (hn : θ.t ≤ n) {v : H} (hv : Pt e θ v = v) :
    ‖pj e n v - sp R n (sgn n) (θ.a n) (pj e n v)‖ ≤ 4 * R.lam n * ‖v‖ := by
  obtain ⟨u, hu⟩ : ∃ u, u = pj e n v - sp R n (sgn n) (θ.a n) (pj e n v) := ⟨_, rfl⟩
  have h1 : sp R n (sgn n) (θ.a n) u = 0 := by rw [hu, map_sub, sp_idem, sub_self]
  have h2 := rate_io e θ hn u
  rw [h1, map_zero, sub_zero] at h2
  have h3 : (inner ℂ u u : ℂ) = inner ℂ (Pt e θ (io e n u)) v := by
    nth_rw 2 [hu]
    rw [inner_sub_right, ← inner_sp, h1, inner_zero_left, sub_zero, inner_pj, inner_Pt, hv]
  rw [← hu]
  have h4 : ‖u‖ * ‖u‖ ≤ 4 * R.lam n * ‖v‖ * ‖u‖ := by
    have h5 : ‖(inner ℂ u u : ℂ)‖ = ‖u‖ * ‖u‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, sq]
      have h6 : ‖((‖u‖ : ℝ) : ℂ)‖ = ‖u‖ := Complex.norm_of_nonneg (norm_nonneg u)
      exact congrArg₂ (· * ·) h6 h6
    rw [← h5, h3]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg v)).trans (le_of_eq ?_))
    ring
  rcases (norm_nonneg u).eq_or_lt with h5 | h5
  · rw [← h5]
    have := R.lam_pos n
    positivity
  · exact le_of_mul_le_mul_right h4 h5

/-- The projection of an annihilated vector to `E_n`. -/
theorem near_ann {θ : Thr R} {n : ℕ} (hn : θ.t ≤ n) {w : H} (hw : Pt e θ w = 0) :
    ‖sp R n (sgn n) (θ.a n) (pj e n w)‖ ≤ 4 * R.lam n * ‖w‖ := by
  obtain ⟨u, hu⟩ : ∃ u, u = sp R n (sgn n) (θ.a n) (pj e n w) := ⟨_, rfl⟩
  have h1 : sp R n (sgn n) (θ.a n) u = u := by rw [hu, sp_idem]
  have h2 := rate_io e θ hn u
  rw [h1] at h2
  have h3 : (inner ℂ u u : ℂ) = -inner ℂ (Pt e θ (io e n u) - io e n u) w := by
    nth_rw 2 [hu]
    rw [← inner_sp, h1, inner_pj, inner_sub_left, inner_Pt, hw, inner_zero_right, zero_sub, neg_neg]
  rw [← hu]
  have h4 : ‖u‖ * ‖u‖ ≤ 4 * R.lam n * ‖w‖ * ‖u‖ := by
    have h5 : ‖(inner ℂ u u : ℂ)‖ = ‖u‖ * ‖u‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, sq]
      have h6 : ‖((‖u‖ : ℝ) : ℂ)‖ = ‖u‖ := Complex.norm_of_nonneg (norm_nonneg u)
      exact congrArg₂ (· * ·) h6 h6
    rw [← h5, h3, norm_neg]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg w)).trans (le_of_eq ?_))
    ring
  rcases (norm_nonneg u).eq_or_lt with h5 | h5
  · rw [← h5]
    have := R.lam_pos n
    positivity
  · exact le_of_mul_le_mul_right h4 h5

theorem kap_mul (n : ℕ) (x : H) :
    (1 + ∑ p, ‖(R.lv n).lev.pr p‖) * (4 * R.lam n * ‖x‖) ≤ 4 * (1 / 2) ^ (n + 6) * ‖x‖ := by
  have h1 := mul_le_mul_of_nonneg_right (R.kap n) (norm_nonneg x)
  linarith

theorem tendsto_kap_seq {f : ℕ → ℕ} (hf : ∀ k, k ≤ f k) (x : H) :
    Tendsto (fun k => 4 * (1 / 2 : ℝ) ^ (f k + 6) * ‖x‖) atTop (𝓝 0) := by
  have h9 : Tendsto (fun k : ℕ => f k + 6) atTop atTop :=
    tendsto_atTop_mono (fun k => (hf k).trans (Nat.le_add_right _ _)) tendsto_id
  have h10 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp h9
  have h11 := (h10.const_mul 4).mul_const ‖x‖
  rwa [mul_zero, zero_mul] at h11

/-- **Infima.** -/
theorem Ht_inf {θ η χ : Thr R} (h : ∀ᶠ n in atTop, χ.a n = θ.a n ⊓ η.a n) {v : H} (h1 : v ∈ Ht e θ) (h2 : v ∈ Ht e η) :
    v ∈ Ht e χ := by
  have key : ∀ᶠ k in atTop, ‖pp e (2 * k) (χ.a (2 * k)) v - io e (2 * k) (pj e (2 * k) v)‖ ≤
      4 * (1 / 2) ^ (2 * k + 6) * ‖v‖ := by
    have h3 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id
    filter_upwards [h3.eventually h, h3.eventually (eventually_ge_atTop θ.t), h3.eventually (eventually_ge_atTop η.t)]
      with k h4 h5 h6
    obtain ⟨n, hn⟩ : ∃ n, n = 2 * k := ⟨_, rfl⟩
    have hs : sgn n = false := decide_eq_false (not_not.2 (hn ▸ even_two_mul k))
    rw [← hn] at h4 h5 h6 ⊢
    rw [pp_apply, ← map_sub, (io e n).norm_map, norm_sub_rev, h4]
    have hz : ∀ (c : R.P n) (p : Om (R.P n)), ¬ p.1.1 ≤ c → ∀ (E : ℝ), ‖pj e n v - sp R n (sgn n) c (pj e n v)‖ ≤ E →
        ‖(R.lv n).lev.pr p (pj e n v)‖ ≤ ‖(R.lv n).lev.pr p‖ * E := fun c p hp E hE => by
      have h7 : (R.lv n).lev.pr p (sp R n (sgn n) c (pj e n v)) = 0 := by
        have h8 : sp R n (sgn n) c (pj e n v) ∈ bl (R.lv n).lev (Sel (sgn n) c) := selProj_mem _ _ _
        refine h8 p ?_
        rw [hs]
        exact hp
      have h8 : (R.lv n).lev.pr p (pj e n v) =
          (R.lv n).lev.pr p (pj e n v - sp R n (sgn n) c (pj e n v)) := by rw [map_sub, h7, sub_zero]
      rw [h8]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg _))
    refine (norm_sub_selProj_le_of (R.lv n).lev (s := sgn n) (a := θ.a n ⊓ η.a n) (c := 4 * R.lam n * ‖v‖)
      (by have := R.lam_pos n; positivity) fun p hp => ?_).trans (kap_mul n v)
    rw [hs] at hp
    have hp' : ¬ p.1.1 ≤ θ.a n ⊓ η.a n := hp
    rw [le_inf_iff, not_and_or] at hp'
    rcases hp' with hp' | hp'
    · exact hz _ p hp' _ (near_fix e h5 h1)
    · exact hz _ p hp' _ (near_fix e h6 h2)
  have h3 : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id
  have h4 : Tendsto (fun k => pp e (2 * k) (χ.a (2 * k)) v - io e (2 * k) (pj e (2 * k) v)) atTop (𝓝 0) :=
    squeeze_zero_norm' key (tendsto_kap_seq (fun k => show k ≤ 2 * k by omega) v)
  have h5 := h4.add ((tendsto_io_pj e v).comp h3)
  rw [zero_add] at h5
  refine tendsto_nhds_unique ((tendsto_Pt e χ v).comp h3) (h5.congr fun k => ?_)
  exact sub_add_cancel _ _

/-- **Suprema.** -/
theorem Pt_sup {θ η χ : Thr R} (h : ∀ᶠ n in atTop, χ.a n = θ.a n ⊔ η.a n) {w : H} (h1 : Pt e θ w = 0)
    (h2 : Pt e η w = 0) : Pt e χ w = 0 := by
  have h3 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id
  have key : ∀ᶠ k in atTop, ‖pp e (2 * k + 1) (χ.a (2 * k + 1)) w‖ ≤ 4 * (1 / 2) ^ (2 * k + 1 + 6) * ‖w‖ := by
    filter_upwards [h3.eventually h, h3.eventually (eventually_ge_atTop θ.t), h3.eventually (eventually_ge_atTop η.t)]
      with k h4 h5 h6
    obtain ⟨n, hn⟩ : ∃ n, n = 2 * k + 1 := ⟨_, rfl⟩
    have hs : sgn n = true := decide_eq_true (by rw [hn, Nat.not_even_iff_odd]; exact odd_two_mul_add_one k)
    rw [← hn] at h4 h5 h6 ⊢
    rw [norm_pp, h4]
    have hz : ∀ (c : R.P n) (p : Om (R.P n)), ¬ c ≤ p.1.2 → ∀ g, (R.lv n).lev.pr p g = g → ∀ E : ℝ,
        ‖sp R n (sgn n) c (pj e n w)‖ ≤ E → ‖(inner ℂ g (pj e n w) : ℂ)‖ ≤ E * ‖g‖ := fun c p hp g hg E hE => by
      have h7 : sp R n (sgn n) c g = g := by
        refine selProj_of_mem _ fun p' hp' => ?_
        rw [← hg, IsLevel.pr_ne]
        rintro rfl
        rw [hs] at hp'
        exact hp' hp
      rw [← h7, inner_sp, h7, mul_comm]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hE (norm_nonneg g))
    refine (norm_selProj_le_of (R.lv n).lev (s := sgn n) (a := θ.a n ⊔ η.a n) (c := 4 * R.lam n * ‖w‖)
      (by have := R.lam_pos n; positivity) fun p hp g hg => ?_).trans (kap_mul n w)
    rw [hs] at hp
    have hp' : ¬ θ.a n ⊔ η.a n ≤ p.1.2 := hp
    rw [sup_le_iff, not_and_or] at hp'
    rcases hp' with hp' | hp'
    · exact hz _ p hp' g hg _ (near_ann e h5 h1)
    · exact hz _ p hp' g hg _ (near_ann e h6 h2)
  exact tendsto_nhds_unique ((tendsto_Pt e χ w).comp h3)
    (squeeze_zero_norm' key (tendsto_kap_seq (fun k => show k ≤ 2 * k + 1 by omega) w))

/-! ### Dimensions -/

/-- **Infinite dimension.** -/
theorem infinite_dim (hd : ∀ n, n ≤ (R.lv n).d) {θ η : Thr R} (h : ∀ᶠ n in atTop, θ.a n < η.a n) :
    ¬ FiniteDimensional ℂ ↥(Ht e η ⊓ (Ht e θ)ᗮ) := by
  intro hfin
  obtain ⟨n, h1, h2, h3, h4⟩ := (h.and ((eventually_ge_atTop θ.t).and ((eventually_ge_atTop η.t).and
    (eventually_gt_atTop (Module.finrank ℂ ↥(Ht e η ⊓ (Ht e θ)ᗮ)))))).exists
  have hle : Pt e η ∘L Pt e θ = Pt e θ := ContinuousLinearMap.ext (Pt_mono e (h.mono fun _ h => h.le))
  let p : Om (R.P n) := ⟨(η.a n, θ.a n), not_le_of_gt h1⟩
  let B : Submodule ℂ (R.lv n).E := ((R.lv n).lev.pr p).toLinearMap.eqLocus LinearMap.id
  let G : (R.lv n).E →L[ℂ] (R.lv n).E := 1 - sp R n (sgn n) (θ.a n)
  have hG : ∀ y, G y = y - sp R n (sgn n) (θ.a n) y := fun _ => rfl
  let D : H →L[ℂ] H := Pt e η - Pt e θ
  have hD : ∀ x, D x ∈ Ht e η ⊓ (Ht e θ)ᗮ := fun x => by
    refine ⟨?_, (mem_Ht_orth e).2 ?_⟩
    · refine (mem_Ht e).2 ?_
      change Pt e η (Pt e η x - Pt e θ x) = Pt e η x - Pt e θ x
      rw [map_sub, Pt_idem, Pt_mono e (h.mono fun _ h => h.le)]
    · change Pt e θ (Pt e η x - Pt e θ x) = 0
      rw [map_sub, Pt_idem, sub_eq_zero]
      refine ext_inner_right ℂ fun y => ?_
      rw [inner_Pt, inner_Pt, Pt_mono e (h.mono fun _ h => h.le), ← inner_Pt]
  let f : (R.lv n).E →ₗ[ℂ] H := D.toLinearMap ∘ₗ (io e n).toLinearMap ∘ₗ G.toLinearMap
  have hf : ∀ y, f y = Pt e η (io e n (G y)) - Pt e θ (io e n (G y)) := fun _ => rfl
  let F : B →ₗ[ℂ] ↥(Ht e η ⊓ (Ht e θ)ᗮ) := (f.codRestrict _ fun y => hD _).comp B.subtype
  have hF : Function.Injective F := (injective_iff_map_eq_zero F).2 fun y hy => by
    have hy1 : (R.lv n).lev.pr p y = y := y.2
    have hy2 : f y = 0 := congrArg Subtype.val hy
    obtain ⟨u, hu⟩ : ∃ u, u = G y := ⟨_, rfl⟩
    -- the block is contained in the space of `b_n`
    have h5 : sp R n (sgn n) (η.a n) (y : (R.lv n).E) = y := by
      refine selProj_of_mem _ (lower_le_sel _ _ _ fun p' hp' => ?_)
      rw [← hy1, IsLevel.pr_ne]
      rintro rfl
      exact hp' (le_refl (η.a n))
    have h6 : sp R n (sgn n) (θ.a n) u = 0 := by rw [hu, hG, map_sub, sp_idem, sub_self]
    have h7 : sp R n (sgn n) (η.a n) u = u := by
      rw [hu, hG, map_sub, h5]
      exact congrArg _ (selProj_selProj _ (sel_mono _ _ h1.le) _)
    have h8 := rate_io e η h3 u
    have h9 := rate_io e θ h2 u
    rw [h7] at h8
    rw [h6, map_zero, sub_zero] at h9
    rw [hf, ← hu, sub_eq_zero] at hy2
    have h10 : ‖u‖ ≤ 8 * R.lam n * ‖u‖ := by
      rw [← (io e n).norm_map u]
      have h11 : io e n u = Pt e θ (io e n u) - (Pt e η (io e n u) - io e n u) := by rw [hy2, sub_sub_cancel]
      have h12 := norm_sub_le (Pt e θ (io e n u)) (Pt e η (io e n u) - io e n u)
      rw [← h11, (io e n).norm_map] at h12
      rw [(io e n).norm_map]
      linarith
    have h11 : 8 * R.lam n ≤ 1 / 2 := by
      have h12 := R.pow n
      have h13 : (1 / 2 : ℝ) ^ (n + 6) ≤ (1 / 2) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      norm_num at h13
      linarith
    have h12 : u = 0 := by
      have h13 := mul_le_mul_of_nonneg_right h11 (norm_nonneg u)
      exact norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg u))
    -- so `y` belongs to the space of `a_n`, which does not contain the block
    have h13 : sp R n (sgn n) (θ.a n) (y : (R.lv n).E) = y :=
      (sub_eq_zero.1 ((hG _).symm.trans (hu.symm.trans h12))).symm
    have h14 : (y : (R.lv n).E) ∈ bl (R.lv n).lev (Sel true (θ.a n)) := by
      rw [← h13]
      exact sel_le_upper _ _ _ (selProj_mem _ _ _)
    exact Subtype.ext (hy1.symm.trans (h14 p fun h15 => h15 (le_refl (θ.a n))))
  have h5 := LinearMap.finrank_le_finrank_of_injective hF
  have h6 : (R.lv n).d ≤ Module.finrank ℂ B := by
    let k : Fin (R.lv n).d → B := fun l => ⟨((R.lv n).S ^ (l : ℕ)) ((R.lv n).v p), by
      change (R.lv n).lev.pr p _ = _
      rw [(R.lv n).lev.pr_pow, ite_eq_left rfl]
      rfl⟩
    have h7 : LinearIndependent ℂ k := by
      refine LinearIndependent.of_comp B.subtype ?_
      exact (R.lv n).lev.li.comp (fun l : Fin (R.lv n).d => (p, l)) fun l l' h8 => congrArg Prod.snd h8
    have h8 := h7.fintype_card_le_finrank
    rwa [Fintype.card_fin] at h8
  have h7 := hd n
  omega

end FinInv.FinHt
