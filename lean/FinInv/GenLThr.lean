import FinInv.GenThread

/-!
# Threads of sets of labels

The notation is that of `FinInv/GenRun.lean`, `FinInv/GenPush.lean` and `FinInv/GenThread.lean`: `R` is a sequence of
finite lattices `P_n` with maps `φ_α : P_{n+1} → P_n` and levels `E_n`, `e` is a limit space, and `pp e n a` is the
projection for the label `a ∈ P_n`.

In `FinInv/GenThread.lean` a thread is a sequence of labels that are mapped to each other. Here a thread `θ` is a
sequence of nonempty sets `I_n ⊆ P_n` such that all maps `φ_α` map `I_{n+1}` into `I_n`, and such that `I_n` has only
one element for infinitely many `n` (`ST`). This contains the elements of a fixed lattice, and also the branches of a
tree, whose labels between two birth times are not determined. For a tree this is a form of Proposition 6.1 of
T. S. Tomar, "Operators with invariant subspaces do not form a Borel set".

* `rate_of`: if all copies `cm c` map `a ∈ P_{n+d}` to the same label `q ∈ P_n`, then the projections of `a` and `q`
  are close to each other, with the bound `er e n x`, which tends to `0`.
* `exists_Ps`, `Ps`: so the projections of the labels in `I_n` converge to an orthogonal projection, for every choice
  of the labels. `near_Ps`: for a given vector `x` they are close to the limit for all labels in `I_n` and all large
  `n`. `rate_Ps`: a bound for the times `n` at which `I_n` has only one element.
* `Hs`: the range of the projection. `Hs_mem_Lat`: it is a closed invariant subspace.
* `Ps_mono`: threads with `a ≤ b` for all `a ∈ I_n`, `b ∈ J_n` and all large `n`.
* `infinite_dim_ST`: if in addition `I_n = {a}`, `J_n = {b}` and `a < b` for infinitely many `n`, then the orthogonal
  complement of the space of `I` in the space of `J` has infinite dimension.
-/

set_option linter.unusedSectionVars false

namespace FinInv.TreeL

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Gen FinInv.FinHt Classical Polynomial Filter Topology

/-- A thread of sets of labels. -/
structure ST {Sig : Set ℂ} (R : GT Sig) where
  /-- The sets of labels. -/
  I : ∀ n, Set (R.P n)
  ne : ∀ n, (I n).Nonempty
  step : ∀ n α, ∀ a ∈ I (n + 1), R.φ n α a ∈ I n
  sing : ∀ N, ∃ n ≥ N, ∃ q, I n = {q}

variable {Sig : Set ℂ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {R : GT Sig}
  (e : Emt R.tw H)

theorem ST.cm_mem (θ : ST R) (n d : ℕ) : ∀ c, ∀ a ∈ θ.I (n + d), GT.cm R n d c a ∈ θ.I n := by
  induction d with
  | zero => exact fun _ _ h => h
  | succ d ih =>
    intro c a ha
    change GT.cm R n d (Prod.snd (show (Bool × R.A (n + d)) × GT.Cp R n d from c)) (R.φ (n + d) _ a) ∈ _
    exact ih _ _ (θ.step (n + d) _ a ha)

/-- **Labels with one image.** -/
theorem rate_of {n d : ℕ} {a : R.P (n + d)} {q : R.P n} (h : ∀ c, GT.cm R n d c a = q) (x : H) :
    ‖pp e (n + d) a x - pp e n q x‖ ≤ er e n x := by
  obtain ⟨z, hz⟩ : ∃ z, z = pj e n x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = (((√(Fintype.card (GT.Cp R n d)) : ℝ) : ℂ)⁻¹) := ⟨_, rfl⟩
  have hj : ∀ y : (R.lv n).E, io e (n + d) (jl R n d fun _ => t • y) = io e n y := fun y => by
    rw [ht]
    exact io_jl n e y d
  have h1 := sp_jl (R := R) n d a fun _ => t • z
  simp only [h, map_smul] at h1
  have h2 : ‖jl R n d fun _ => t • z‖ = ‖z‖ := by rw [← (io e (n + d)).norm_map, hj, (io e n).norm_map]
  rw [h2, ← (io e (n + d)).norm_map, map_sub, hj] at h1
  have h3 : pp e (n + d) a (io e n z) =
      io e (n + d) (sp R (n + d) (sgn (n + d)) a (jl R n d fun _ => t • z)) := by
    rw [← hj z, pp_apply, pj_io]
  have h4 : pp e n q x = io e n (sp R n (sgn n) q z) := by rw [hz]; rfl
  have h5 : pp e (n + d) a x - pp e n q x = pp e (n + d) a (x - io e n z) +
      (pp e (n + d) a (io e n z) - pp e n q x) := by
    rw [map_sub]
    abel
  rw [h5, h3, h4]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h1.trans ?_))
  · refine (norm_pp_le e _ _ _).trans (le_of_eq ?_)
    rw [hz]
    rfl
  · exact mul_le_mul_of_nonneg_left (hz ▸ norm_pj_le e n x) (by linarith [R.lam_pos n])

/-- **The rate** for a thread. -/
theorem ST.rate (θ : ST R) {n m : ℕ} {q : R.P n} (hq : θ.I n = {q}) (hm : n ≤ m) {a : R.P m} (ha : a ∈ θ.I m) (x : H) :
    ‖pp e m a x - pp e n q x‖ ≤ er e n x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine rate_of e (fun c => ?_) x
  have h1 := θ.cm_mem n d c a ha
  rw [hq] at h1
  exact h1

/-- A chosen label. -/
noncomputable def ST.b (θ : ST R) (n : ℕ) : R.P n := (θ.ne n).choose

theorem ST.b_mem (θ : ST R) (n : ℕ) : θ.b n ∈ θ.I n := (θ.ne n).choose_spec

theorem exists_Ps (θ : ST R) : ∃ P : H →L[ℂ] H, ∀ x, Tendsto (fun n => pp e n (θ.b n) x) atTop (𝓝 (P x)) := by
  have h1 : ∀ x, CauchySeq fun n => pp e n (θ.b n) x := fun x => by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := ((tendsto_er e x).eventually_lt_const hε).exists_forall_of_atTop
    obtain ⟨n, hn, q, hq⟩ := θ.sing N
    have h2 : θ.b n = q := by
      have h3 := θ.b_mem n
      rw [hq] at h3
      exact h3
    refine ⟨n, fun m hm => ?_⟩
    rw [dist_eq_norm, h2]
    exact (θ.rate e hq hm (θ.b_mem m) x).trans_lt (hN n hn)
  choose f hf using fun x => cauchySeq_tendsto_of_complete (h1 x)
  exact ⟨continuousLinearMapOfTendsto (fun n => pp e n (θ.b n)) (f := f) (tendsto_pi_nhds.2 hf), hf⟩

/-- **The projection of a thread.** -/
noncomputable def Ps (θ : ST R) : H →L[ℂ] H := (exists_Ps e θ).choose

theorem tendsto_Ps (θ : ST R) (x : H) : Tendsto (fun n => pp e n (θ.b n) x) atTop (𝓝 (Ps e θ x)) :=
  (exists_Ps e θ).choose_spec x

/-- **The rate** for the limit. -/
theorem rate_Ps (θ : ST R) {n : ℕ} {q : R.P n} (hq : θ.I n = {q}) (x : H) : ‖Ps e θ x - pp e n q x‖ ≤ er e n x := by
  refine le_of_tendsto ((tendsto_Ps e θ x).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact θ.rate e hq hm (θ.b_mem m) x

/-- **All labels** are close to the limit. -/
theorem near_Ps (θ : ST R) (x : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ a ∈ θ.I m, ‖pp e m a x - Ps e θ x‖ ≤ ε := by
  obtain ⟨N, hN⟩ := ((tendsto_er e x).eventually_lt_const (half_pos hε)).exists_forall_of_atTop
  obtain ⟨n, hn, q, hq⟩ := θ.sing N
  refine ⟨n, fun m hm a ha => ?_⟩
  have h1 := θ.rate e hq hm ha x
  have h2 := rate_Ps e θ hq x
  have h3 := norm_sub_le (pp e m a x - pp e n q x) (Ps e θ x - pp e n q x)
  rw [sub_sub_sub_cancel_right] at h3
  linarith [hN n hn]

/-- Other choices of the labels. -/
theorem tendsto_Ps_of (θ : ST R) {s : ∀ n, R.P n} (hs : ∀ n, s n ∈ θ.I n) (x : H) :
    Tendsto (fun n => pp e n (s n) x) atTop (𝓝 (Ps e θ x)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := near_Ps e θ x (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm]
  exact (hN m hm _ (hs m)).trans_lt (half_lt_self hε)

theorem norm_Ps_le (θ : ST R) (x : H) : ‖Ps e θ x‖ ≤ ‖x‖ :=
  le_of_tendsto (tendsto_Ps e θ x).norm (Eventually.of_forall fun n => norm_pp_le e n _ x)

theorem inner_Ps (θ : ST R) (x y : H) : inner ℂ (Ps e θ x) y = (inner ℂ x (Ps e θ y) : ℂ) :=
  tendsto_nhds_unique ((tendsto_Ps e θ x).inner tendsto_const_nhds)
    (((tendsto_const_nhds (x := x)).inner (tendsto_Ps e θ y)).congr fun n => (inner_pp e n _ x y).symm)

theorem Ps_of_tendsto (θ : ST R) {x : ℕ → H} {y : H} (h : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => pp e n (θ.b n) (x n)) atTop (𝓝 (Ps e θ y)) := by
  have h1 : Tendsto (fun n => pp e n (θ.b n) (x n - y)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => norm_pp_le e n _ _) (tendsto_iff_norm_sub_tendsto_zero.1 h)
  have h2 := h1.add (tendsto_Ps e θ y)
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  rw [map_sub, sub_add_cancel]

/-- **Threads with `a ≤ b`.** -/
theorem Ps_mono {θ η : ST R} (h : ∀ᶠ n in atTop, ∀ a ∈ θ.I n, ∀ b ∈ η.I n, a ≤ b) (x : H) :
    Ps e η (Ps e θ x) = Ps e θ x := by
  refine tendsto_nhds_unique (Ps_of_tendsto e η (tendsto_Ps e θ x)) ((tendsto_Ps e θ x).congr' ?_)
  filter_upwards [h] with n hn
  rw [pp_apply, pp_apply, pj_io]
  exact congrArg _ (selProj_selProj _ (sel_mono _ _ (hn _ (θ.b_mem n) _ (η.b_mem n))) _).symm

theorem Ps_idem (θ : ST R) (x : H) : Ps e θ (Ps e θ x) = Ps e θ x := by
  refine tendsto_nhds_unique (Ps_of_tendsto e θ (tendsto_Ps e θ x)) ((tendsto_Ps e θ x).congr fun n => ?_)
  exact (pp_idem e n _ x).symm

/-! ### The subspace -/

/-- **The subspace of a thread.** -/
noncomputable def Hs (θ : ST R) : Submodule ℂ H := (Ps e θ).toLinearMap.eqLocus LinearMap.id

theorem mem_Hs {θ : ST R} {x : H} : x ∈ Hs e θ ↔ Ps e θ x = x := Iff.rfl

theorem Ps_mem (θ : ST R) (x : H) : Ps e θ x ∈ Hs e θ := Ps_idem e θ x

theorem isClosed_Hs (θ : ST R) : IsClosed (Hs e θ : Set H) := isClosed_eq (Ps e θ).continuous continuous_id

theorem mem_Hs_orth {θ : ST R} {x : H} : x ∈ (Hs e θ)ᗮ ↔ Ps e θ x = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    have h1 := h _ (Ps_mem e θ x)
    rw [← Ps_idem, inner_Ps] at h1
    exact inner_self_eq_zero.1 h1
  · intro h u hu
    rw [← (mem_Hs e).1 hu, inner_Ps, h, inner_zero_right]

theorem Hs_mono {θ η : ST R} (h : ∀ᶠ n in atTop, ∀ a ∈ θ.I n, ∀ b ∈ η.I n, a ≤ b) : Hs e θ ≤ Hs e η := fun x hx => by
  have h1 := Ps_mono e h x
  rw [(mem_Hs e).1 hx] at h1
  exact h1

/-- **Invariance.** -/
theorem Hs_mem_Lat (θ : ST R) : Hs e θ ∈ Lat e.T := by
  refine ⟨isClosed_Hs e θ, fun x hx => ?_⟩
  have h1 : Tendsto (fun n => pp e n (θ.b n) x) atTop (𝓝 x) := by
    have h2 := tendsto_Ps e θ x
    rwa [(mem_Hs e).1 hx] at h2
  have h2 : Tendsto (fun n => e.st n (pp e n (θ.b n) x)) atTop (𝓝 (e.T x)) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := H) (F := H)).continuous.tendsto (e.T, x)).comp
      (e.tendsto_T.prodMk_nhds h1)
  refine tendsto_nhds_unique (Ps_of_tendsto e θ h2) (h2.congr fun n => ?_)
  have h4 : e.st n (pp e n (θ.b n) x) = io e n ((R.lv n).S (sp R n (sgn n) (θ.b n) (pj e n x))) := e.st_self n _
  rw [h4, pp_apply, pj_io, sp_S]

/-! ### Dimensions -/

theorem rate_Ps_io (θ : ST R) {n : ℕ} {q : R.P n} (hq : θ.I n = {q}) (y : (R.lv n).E) :
    ‖Ps e θ (io e n y) - io e n (sp R n (sgn n) q y)‖ ≤ 4 * R.lam n * ‖y‖ := by
  have h1 := rate_Ps e θ hq (io e n y)
  unfold er at h1
  rw [rs_io, zero_add, (io e n).norm_map, pp_apply, pj_io] at h1
  exact h1

/-- **Infinite dimension.** -/
theorem infinite_dim_ST (hd : ∀ n, n ≤ (R.lv n).d) {θ η : ST R}
    (hle : ∀ᶠ n in atTop, ∀ a ∈ θ.I n, ∀ b ∈ η.I n, a ≤ b)
    (h : ∀ N, ∃ n ≥ N, ∃ a b, θ.I n = {a} ∧ η.I n = {b} ∧ a < b) :
    ¬ FiniteDimensional ℂ ↥(Hs e η ⊓ (Hs e θ)ᗮ) := by
  intro hfin
  obtain ⟨n, h4, a, b, h2, h3, h1⟩ := h (Module.finrank ℂ ↥(Hs e η ⊓ (Hs e θ)ᗮ) + 1)
  let p : Om (R.P n) := ⟨(b, a), not_le_of_gt h1⟩
  let B : Submodule ℂ (R.lv n).E := ((R.lv n).lev.pr p).toLinearMap.eqLocus LinearMap.id
  let G : (R.lv n).E →L[ℂ] (R.lv n).E := 1 - sp R n (sgn n) a
  have hG : ∀ y, G y = y - sp R n (sgn n) a y := fun _ => rfl
  let D : H →L[ℂ] H := Ps e η - Ps e θ
  have hD : ∀ x, D x ∈ Hs e η ⊓ (Hs e θ)ᗮ := fun x => by
    refine ⟨?_, (mem_Hs_orth e).2 ?_⟩
    · refine (mem_Hs e).2 ?_
      change Ps e η (Ps e η x - Ps e θ x) = Ps e η x - Ps e θ x
      rw [map_sub, Ps_idem, Ps_mono e hle]
    · change Ps e θ (Ps e η x - Ps e θ x) = 0
      rw [map_sub, Ps_idem, sub_eq_zero]
      refine ext_inner_right ℂ fun y => ?_
      rw [inner_Ps, inner_Ps, Ps_mono e hle, ← inner_Ps]
  let f : (R.lv n).E →ₗ[ℂ] H := D.toLinearMap ∘ₗ (io e n).toLinearMap ∘ₗ G.toLinearMap
  have hf : ∀ y, f y = Ps e η (io e n (G y)) - Ps e θ (io e n (G y)) := fun _ => rfl
  let F : B →ₗ[ℂ] ↥(Hs e η ⊓ (Hs e θ)ᗮ) := (f.codRestrict _ fun y => hD _).comp B.subtype
  have hF : Function.Injective F := (injective_iff_map_eq_zero F).2 fun y hy => by
    have hy1 : (R.lv n).lev.pr p y = y := y.2
    have hy2 : f y = 0 := congrArg Subtype.val hy
    obtain ⟨u, hu⟩ : ∃ u, u = G y := ⟨_, rfl⟩
    -- the block is contained in the space of `b`
    have h5 : sp R n (sgn n) b (y : (R.lv n).E) = y := by
      refine selProj_of_mem _ (lower_le_sel _ _ _ fun p' hp' => ?_)
      rw [← hy1, IsLevel.pr_ne]
      rintro rfl
      exact hp' (le_refl b)
    have h6 : sp R n (sgn n) a u = 0 := by rw [hu, hG, map_sub, sp_idem, sub_self]
    have h7 : sp R n (sgn n) b u = u := by
      rw [hu, hG, map_sub, h5]
      exact congrArg _ (selProj_selProj _ (sel_mono _ _ h1.le) _)
    have h8 := rate_Ps_io e η h3 u
    have h9 := rate_Ps_io e θ h2 u
    rw [h7] at h8
    rw [h6, map_zero, sub_zero] at h9
    rw [hf, ← hu, sub_eq_zero] at hy2
    have h10 : ‖u‖ ≤ 8 * R.lam n * ‖u‖ := by
      rw [← (io e n).norm_map u]
      have h11 : io e n u = Ps e θ (io e n u) - (Ps e η (io e n u) - io e n u) := by rw [hy2, sub_sub_cancel]
      have h12 := norm_sub_le (Ps e θ (io e n u)) (Ps e η (io e n u) - io e n u)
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
    -- so `y` belongs to the space of `a`, which does not contain the block
    have h13 : sp R n (sgn n) a (y : (R.lv n).E) = y :=
      (sub_eq_zero.1 ((hG _).symm.trans (hu.symm.trans h12))).symm
    have h14 : (y : (R.lv n).E) ∈ bl (R.lv n).lev (Sel true a) := by
      rw [← h13]
      exact sel_le_upper _ _ _ (selProj_mem _ _ _)
    exact Subtype.ext (hy1.symm.trans (h14 p fun h15 => h15 (le_refl a)))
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

end FinInv.TreeL
