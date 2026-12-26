import FinInv.CompLatRun

/-!
# The projections `P_z`

The notation is that of `FinInv/CompLatRun.lean`. Let `R` be a run of the recursion for a compact ordered lattice `X`,
and `e` an embedding of its levels `E_n` into `H`. This is Lemma 6.1 and Proposition 6.2 of T. S. Tomar, "Compact
lattices of invariant subspaces", version 3.

* `io n`, `pj n`: the isometry `E_n → H` and its adjoint. `pl n s L`: the projection of `H` onto the lower
  (`s = false`) or upper (`s = true`) space of `L ∈ ℒ_n` in `E_n`. `pp n t z = pl n s_n ⟨z⟩_t`, with the sign `s_n` of
  the step `n`.
* `one_level`: for `x ∈ E_n` and `L ∈ ℒ_{n+1}` the projection of `x` onto the lower or upper space of `L` is close to
  the vector with the components `|K|^{-1/2} P_{φ_α(L)} x`.
* `level_point`, `level_pt`: **Lemma 6.1**. With (P2) and (P1) one can replace `φ_α(L)` by `⟨c_{L,α}⟩`, and, for
  `L = ⟨z⟩_t`, by `⟨z⟩`. The constants are `4 λ_n` and `8 λ_n`.
* `Pz z`: the strong limit of the `pp n t z`; it does not depend on `t`. `norm_Pz_sub_le`:
  `‖P_z x - pp m t z x‖ ≤ 16 λ_n ‖x‖` for `x ∈ E_n`, `m > n`.
* **Proposition 6.2**: `Pz_idem`, `inner_Pz` (an orthogonal projection), `Pz_inner`, `Pz_outer` ((6.4) and (6.5)),
  `continuous_Pz`, `Pz_bot`, `Pz_top`, `Hz_mono`, `le_of_Hz_le`, `not_finiteDimensional_Hz`, `Hz_mem_Lat`, for the
  range `Hz z` of `P_z`. As the paper says, the arguments for (b) to (d) are those of W. Yuan and Z. Ren.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Filter Topology FinInv.Base0 FinInv.Q81 ISP ISP.Base41 Classical

universe u

/-! ### Averages over the copies -/

section Averages

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem cp_sub (f g : ι → E) : cp f - cp g = cp fun i => f i - g i := piLp_ext fun i => (smul_sub _ (f i) (g i)).symm

theorem norm_sq_cp [Nonempty ι] (f : ι → E) : ‖cp f‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖f i‖ ^ 2 := by
  have hA : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖(((√(Fintype.card ι) : ℝ) : ℂ)⁻¹) • f i‖ ^ 2 = _
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt hA.le]

theorem norm_cp_le [Nonempty ι] {f : ι → E} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i, ‖f i‖ ≤ c) : ‖cp f‖ ≤ c := by
  have hA : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hc two_ne_zero).1 ?_
  rw [norm_sq_cp, inv_mul_le_iff₀ hA]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hf i) 2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- If `f` vanishes for all but a proportion `η²` of the indices `α`, then `cp f` is small. -/
theorem norm_cp_le_of_ncard {A : Type} [Fintype A] [Nonempty A] {f : A → E} {η c : ℝ} (hη : 0 ≤ η) (hc : 0 ≤ c)
    {B : Set A} (hB : (B.ncard : ℝ) ≤ η ^ 2 * Fintype.card A) (hf : ∀ α, ‖f α‖ ≤ c) (hf0 : ∀ α ∉ B, f α = 0) :
    ‖cp fun i : Bool × A => f i.2‖ ≤ η * c := by
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have h1 : ∑ α, ‖f α‖ ^ 2 ≤ B.ncard * c ^ 2 := by
    have h2 : ∀ α, ‖f α‖ ^ 2 ≤ if α ∈ B then c ^ 2 else 0 := fun α => by
      split_ifs with h3
      · exact pow_le_pow_left₀ (norm_nonneg _) (hf α) 2
      · rw [hf0 α h3, norm_zero, zero_pow two_ne_zero]
    refine (Finset.sum_le_sum fun α _ => h2 α).trans (le_of_eq ?_)
    have h3 := ncard_eq_card fun α => α ∈ B
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, ← h3]
    rfl
  rw [norm_sq_cp, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool]
  push_cast
  rw [inv_mul_le_iff₀ (by positivity)]
  have h2 := h1.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg c))
  nlinarith

end Averages

/-! ### The levels of a run in `H` -/

section Levels

variable {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] {χ : ℕ → X → ℝ} [hχ : Fact (IsDetermining χ)]
  {Sig : Set ℂ} {ζ : ℕ → ℂ} {R : Run χ Sig ζ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (e : Emt R.tw H)

/-- The lattice `ℒ_n`. -/
abbrev Run.lat (R : Run χ Sig ζ) (n : ℕ) : Type := FL χ (R.st n).k (R.st n).N

/-- The number `λ_n`. -/
abbrev Run.lam (R : Run χ Sig ζ) (n : ℕ) : ℝ := (R.st n).lam

/-- The element `⟨z⟩_t` of `ℒ_n`. -/
noncomputable abbrev Run.pt (R : Run χ Sig ζ) (n : ℕ) (t : Shift) (z : X) : R.lat n :=
  FinInv.CompLat.pt χ (R.st n).k (R.st n).N t z

/-- The inclusion of `E_n` into `E_{n+1}`. -/
noncomputable def Run.J (R : Run χ Sig ζ) (n : ℕ) : (R.st n).lv.E →ₗᵢ[ℂ] (R.st (n + 1)).lv.E := jm (R.sp n).V

/-- The inclusion of `E_n` into `H`. -/
noncomputable def io (n : ℕ) : (R.st n).lv.E →ₗᵢ[ℂ] H := e.ι n

theorem io_J (n : ℕ) (x : (R.st n).lv.E) : io e (n + 1) (R.J n x) = io e n x := e.ι_J n x

theorem exists_lift {n m : ℕ} (h : n ≤ m) (x : (R.st n).lv.E) : ∃ x' : (R.st m).lv.E, io e m x' = io e n x := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨x, rfl⟩
  | succ m h ih =>
    obtain ⟨x', hx'⟩ := ih
    exact ⟨R.J m x', (io_J e m x').trans hx'⟩

/-- The adjoint of the inclusion. -/
noncomputable def pj (n : ℕ) : H →L[ℂ] (R.st n).lv.E := e.P n

theorem inner_pj (n : ℕ) (x : (R.st n).lv.E) (y : H) : inner ℂ x (pj e n y) = inner ℂ (io e n x) y := e.inner_P n x y

theorem inner_pj' (n : ℕ) (x : (R.st n).lv.E) (y : H) : inner ℂ (pj e n y) x = inner ℂ y (io e n x) := by
  rw [← inner_conj_symm, inner_pj, inner_conj_symm]

theorem pj_io (n : ℕ) (x : (R.st n).lv.E) : pj e n (io e n x) = x := e.P_ι n x

theorem norm_pj_le (n : ℕ) (y : H) : ‖pj e n y‖ ≤ ‖y‖ := e.norm_P_le n y

theorem exists_near (x : H) {ε : ℝ} (hε : 0 < ε) (N : ℕ) : ∃ n ≥ N, ∃ y : (R.st n).lv.E, ‖io e n y - x‖ < ε := by
  obtain ⟨n, hn⟩ := e.dense x ε hε
  obtain ⟨y, hy⟩ := hn (max n N) (le_max_left _ _)
  exact ⟨max n N, le_max_right _ _, y, hy⟩

theorem tendsto_io_pj (x : H) : Tendsto (fun n => io e n (pj e n x)) atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := e.dense x (ε / 2) (half_pos hε)
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : (R.st m).lv.E, ‖io e m y - x‖ < ε / 2 := hn m hm
  have h0 : io e m (pj e m x) - x = io e m (pj e m (x - io e m y)) + (io e m y - x) := by
    rw [map_sub, map_sub, pj_io]
    abel
  rw [dist_eq_norm, h0]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  have h1 : ‖io e m (pj e m (x - io e m y))‖ ≤ ‖io e m y - x‖ := by
    rw [(io e m).norm_map, norm_sub_rev (io e m y)]
    exact norm_pj_le e m _
  linarith

/-! ### The numbers `λ_n` -/

theorem Run.lam_pos (R : Run χ Sig ζ) (n : ℕ) : 0 < R.lam n := (R.st n).lam_pos

theorem Run.lam_le (R : Run χ Sig ζ) (n : ℕ) : R.lam n ≤ (1 / 2) ^ n :=
  (R.ok n).pow.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

theorem Run.lam_le_one (R : Run χ Sig ζ) (n : ℕ) : R.lam n ≤ 1 :=
  (R.lam_le n).trans (pow_le_one₀ (by norm_num) (by norm_num))

theorem Run.tendsto_lam (R : Run χ Sig ζ) : Tendsto R.lam atTop (𝓝 0) :=
  squeeze_zero (fun n => (R.lam_pos n).le) R.lam_le (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem Run.lam_anti (R : Run χ Sig ζ) {n m : ℕ} (h : n ≤ m) : R.lam m ≤ R.lam n := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    have h1 := (R.sp m).half
    have h2 := R.lam_pos m
    change (R.st (m + 1)).lam ≤ _
    change 0 < (R.st m).lam at h2
    change (R.st m).lam ≤ _ at ih
    linarith

theorem Run.sum_lam_le (R : Run χ Sig ζ) {n m : ℕ} (h : n ≤ m) :
    ∑ j ∈ Finset.Ico n m, R.lam j ≤ 2 * R.lam n - 2 * R.lam m := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [Finset.Ico_self, Finset.sum_empty, sub_self]
  | succ m h ih =>
    rw [Finset.sum_Ico_succ_top h]
    have h1 : R.lam (m + 1) ≤ R.lam m / 2 := (R.sp m).half
    linarith

/-! ### Projections on the levels -/

/-- The projection of `H` onto the lower or upper space of `L` in `E_n`. -/
noncomputable def pl (n : ℕ) (s : Bool) (L : R.lat n) : H →L[ℂ] H :=
  (io e n).toContinuousLinearMap ∘L selProj (R.st n).lv.lev s L ∘L pj e n

theorem pl_apply (n : ℕ) (s : Bool) (L : R.lat n) (x : H) :
    pl e n s L x = io e n (selProj (R.st n).lv.lev s L (pj e n x)) := rfl

theorem pl_io (n : ℕ) (s : Bool) (L : R.lat n) (x : (R.st n).lv.E) :
    pl e n s L (io e n x) = io e n (selProj (R.st n).lv.lev s L x) := by
  rw [pl_apply, pj_io]

theorem norm_pl_le (n : ℕ) (s : Bool) (L : R.lat n) (x : H) : ‖pl e n s L x‖ ≤ ‖x‖ := by
  rw [pl_apply, (io e n).norm_map]
  exact (norm_selProj_le _ _ _).trans (norm_pj_le e n x)

/-- `⟨z⟩_t` in the level `n`, with the sign of the step `n`. -/
noncomputable def pp (n : ℕ) (t : Shift) (z : X) : H →L[ℂ] H := pl e n (sgn n) (R.pt n t z)

theorem norm_pp_le (n : ℕ) (t : Shift) (z : X) (x : H) : ‖pp e n t z x‖ ≤ ‖x‖ := norm_pl_le e n _ _ x

section SelProj

variable {P E : Type} [Lattice P] [BoundedOrder P] [Fintype P] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ} (h : IsLevel S v d)

theorem selProj_of_mem {s : Bool} {a : P} {x : E} (hx : x ∈ bl h (Sel s a)) : selProj h s a x = x :=
  Submodule.starProjection_eq_self_iff.2 hx

theorem selProj_eq_zero {s : Bool} {a : P} {x : E} (hx : ∀ g ∈ bl h (Sel s a), inner ℂ x g = 0) :
    selProj h s a x = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).2 ((Submodule.mem_orthogonal' _ _).2 hx)

/-- The lower space is contained in the lower and in the upper space. -/
theorem lower_le_sel (s : Bool) (a : P) : bl h (Sel false a) ≤ bl h (Sel s a) := fun x hx p hp => hx p fun h1 => hp (by
  cases s
  · exact h1
  · exact fun h2 => p.2 (le_trans (show p.1.1 ≤ a from h1) h2))

/-- The lower and the upper space are contained in the upper space. -/
theorem sel_le_upper (s : Bool) (a : P) : bl h (Sel s a) ≤ bl h (Sel true a) := by
  cases s
  · exact lower_le_sel h true a
  · exact le_rfl

theorem sel_mono (s : Bool) {a b : P} (hab : a ≤ b) : bl h (Sel s a) ≤ bl h (Sel s b) := fun _ hx p hp =>
  hx p fun h1 => hp (h1.mono hab)

/-- The projection onto a smaller space. -/
theorem selProj_selProj {s s' : Bool} {a b : P} (hab : bl h (Sel s a) ≤ bl h (Sel s' b)) (x : E) :
    selProj h s' b (selProj h s a x) = selProj h s a x := selProj_of_mem h (hab (selProj_mem h a x))

theorem inner_selProj (s : Bool) (a : P) (x y : E) :
    inner ℂ (selProj h s a x) y = inner ℂ x (selProj h s a y) := Submodule.inner_starProjection_left_eq_right _ x y

end SelProj

/-- **One level.** -/
theorem one_level (n : ℕ) (s : Bool) (L : R.lat (n + 1)) (x : (R.st n).lv.E) :
    ‖selProj (R.st (n + 1)).lv.lev s L (R.J n x) -
      (R.sp n).V (cp fun i => selProj (R.st n).lv.lev (sgn n) ((R.sp n).φ i.2 L) x)‖ ≤ 2 * R.lam n * ‖x‖ := by
  obtain ⟨⟨y, hy, h1⟩, y', hy', h2⟩ := (R.sp n).proj x L
  set x' := (R.sp n).V (cp fun i => selProj (R.st n).lv.lev (sgn n) ((R.sp n).φ i.2 L) x) with hx'
  set x'' := (R.sp n).V (cp fun i => x - selProj (R.st n).lv.lev (sgn n) ((R.sp n).φ i.2 L) x) with hx''
  have h3 : R.J n x = x' + x'' := by
    have h4 : x'' = R.J n x - x' := by
      rw [hx'', ← cp_sub, map_sub]
      rfl
    rw [h4]
    abel
  set Q := selProj (R.st (n + 1)).lv.lev s L with hQ
  have h5 : Q y = y := selProj_of_mem _ (lower_le_sel _ s L hy)
  have h6 : Q y' = 0 := selProj_eq_zero _ fun g hg => hy' g (sel_le_upper _ s L hg)
  have h7 : Q (R.J n x) - x' = Q (x'' - y') - ((x' - y) - Q (x' - y)) := by
    rw [h3, map_add, map_sub, map_sub, h5, h6]
    abel
  rw [h7]
  refine (norm_sub_le _ _).trans ?_
  have h8 := (norm_selProj_le (s := s) (R.st (n + 1)).lv.lev L (x'' - y')).trans h2
  have h9 := (norm_sub_selProj_le (s := s) (R.st (n + 1)).lv.lev L (x' - y)).trans h1
  change ‖Q (x'' - y')‖ + ‖(x' - y) - Q (x' - y)‖ ≤ 2 * (R.st n).lam * ‖x‖
  linarith

/-- A change of the elements of `ℒ_n` at few indices. -/
theorem change_few (n : ℕ) {f g : (R.sp n).A → R.lat n}
    (h : ({α | f α ≠ g α}.ncard : ℝ) ≤ R.lam n ^ 2 * Fintype.card (R.sp n).A) (x : (R.st n).lv.E) :
    ‖(R.sp n).V (cp fun i => selProj (R.st n).lv.lev (sgn n) (f i.2) x) -
      (R.sp n).V (cp fun i => selProj (R.st n).lv.lev (sgn n) (g i.2) x)‖ ≤ 2 * R.lam n * ‖x‖ := by
  rw [← map_sub, (R.sp n).V.norm_map, cp_sub]
  have h1 := norm_cp_le_of_ncard (f := fun α => selProj (R.st n).lv.lev (sgn n) (f α) x -
    selProj (R.st n).lv.lev (sgn n) (g α) x) (R.lam_pos n).le (c := 2 * ‖x‖) (by positivity) h (fun α => by
      refine (norm_sub_le _ _).trans ?_
      have h2 := norm_selProj_le (s := sgn n) (R.st n).lv.lev (f α) x
      have h3 := norm_selProj_le (s := sgn n) (R.st n).lv.lev (g α) x
      linarith) fun α hα => by
      have h2 : f α = g α := not_not.1 hα
      rw [h2, sub_self]
  refine h1.trans (le_of_eq ?_)
  ring

/-- **Lemma 6.1(a).** -/
theorem level_point (n : ℕ) (s : Bool) (L : R.lat (n + 1)) (x : (R.st n).lv.E) :
    ‖selProj (R.st (n + 1)).lv.lev s L (R.J n x) - (R.sp n).V (cp fun i =>
      selProj (R.st n).lv.lev (sgn n) (R.pt n ((R.sp n).t i.2) ((R.sp n).c L i.2)) x)‖ ≤ 4 * R.lam n * ‖x‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (one_level n s L x) (change_few n ((R.sp n).p2 L) x)).trans (le_of_eq ?_))
  ring

/-- Lemma 6.1(b), one level. -/
theorem level_pt_one (n : ℕ) (s : Bool) (t : Shift) (z : X) (x : (R.st n).lv.E) :
    ‖selProj (R.st (n + 1)).lv.lev s (R.pt (n + 1) t z) (R.J n x) - (R.sp n).V (cp fun i =>
      selProj (R.st n).lv.lev (sgn n) (R.pt n ((R.sp n).t i.2) z) x)‖ ≤ 4 * R.lam n * ‖x‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (one_level n s (R.pt (n + 1) t z) x) (change_few n ((R.sp n).p1 z t) x)).trans (le_of_eq ?_))
  ring

/-- The average of the projections `pp n t_κ z x` over the copies. -/
noncomputable def av (n : ℕ) (z : X) (x : (R.st n).lv.E) : H :=
  io e (n + 1) ((R.sp n).V (cp fun i => selProj (R.st n).lv.lev (sgn n) (R.pt n ((R.sp n).t i.2) z) x))

/-- **Lemma 6.1(b).** -/
theorem level_pt {n m : ℕ} (h : n + 1 ≤ m) (z : X) (x : (R.st n).lv.E) :
    ∀ t, ‖pp e m t z (io e n x) - av e n z x‖ ≤ 4 * (∑ j ∈ Finset.Ico n m, R.lam j) * ‖x‖ := by
  induction m, h using Nat.le_induction with
  | base =>
    intro t
    have h1 := level_pt_one n (sgn (n + 1)) t z x
    unfold pp av
    rw [← io_J e n x, pl_io, ← map_sub, (io e (n + 1)).norm_map, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self,
      Finset.sum_empty, zero_add]
    exact h1
  | succ m h ih =>
    intro t
    have hnm : n ≤ m := by omega
    obtain ⟨x', hx'⟩ := exists_lift e hnm x
    obtain ⟨y', hy'⟩ := exists_lift e h
      ((R.sp n).V (cp fun i => selProj (R.st n).lv.lev (sgn n) (R.pt n ((R.sp n).t i.2) z) x))
    have hy : av e n z x = io e m y' := hy'.symm
    have hxn : ‖x'‖ = ‖x‖ := by rw [← (io e m).norm_map, hx', (io e n).norm_map]
    have h1 := level_pt_one m (sgn (m + 1)) t z x'
    set f : Bool × (R.sp m).A → (R.st m).lv.E := fun i =>
      selProj (R.st m).lv.lev (sgn m) (R.pt m ((R.sp m).t i.2) z) x' with hf
    have h2 : ‖(R.sp m).V (cp f) - R.J m y'‖ ≤ 4 * (∑ j ∈ Finset.Ico n m, R.lam j) * ‖x‖ := by
      have h3 : (R.sp m).V (cp f) - R.J m y' = (R.sp m).V (cp fun i => f i - y') := by
        rw [← cp_sub, map_sub]
        rfl
      rw [h3, (R.sp m).V.norm_map]
      refine norm_cp_le (mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => (R.lam_pos j).le))
        (norm_nonneg x)) fun i => ?_
      have h4 := ih ((R.sp m).t i.2)
      rw [hy, ← hx'] at h4
      unfold pp at h4
      rwa [pl_io, ← map_sub, (io e m).norm_map] at h4
    have h3 : pp e (m + 1) t z (io e n x) - av e n z x =
        io e (m + 1) (selProj (R.st (m + 1)).lv.lev (sgn (m + 1)) (R.pt (m + 1) t z) (R.J m x') - R.J m y') := by
      unfold pp
      rw [hy, ← hx', ← io_J e m x', pl_io, ← io_J e m y', map_sub]
    rw [h3, (io e (m + 1)).norm_map, Finset.sum_Ico_succ_top hnm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((R.sp m).V (cp f)) _).trans ?_
    rw [hxn] at h1
    have h4 := add_le_add h1 h2
    refine h4.trans (le_of_eq ?_)
    ring

theorem level_pt' {n m : ℕ} (h : n + 1 ≤ m) (t : Shift) (z : X) (x : (R.st n).lv.E) :
    ‖pp e m t z (io e n x) - av e n z x‖ ≤ 8 * R.lam n * ‖x‖ := by
  refine (level_pt e h z x t).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
  have h1 := R.sum_lam_le (show n ≤ m by omega)
  have h2 := R.lam_pos m
  linarith

/-! ### The limit -/

theorem cauchySeq_pp (z : X) (x : H) : CauchySeq fun n => pp e n zeroShift z x := by
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨n, hn, y, hy⟩ : ∃ n, ∃ _ : 16 * R.lam n * (‖x‖ + 1) < ε / 4, ∃ y : (R.st n).lv.E,
      ‖io e n y - x‖ < min 1 (ε / 4) := by
    have h1 : Tendsto (fun n => 16 * R.lam n * (‖x‖ + 1)) atTop (𝓝 (16 * 0 * (‖x‖ + 1))) :=
      (R.tendsto_lam.const_mul 16).mul_const _
    rw [mul_zero, zero_mul] at h1
    obtain ⟨N, hN⟩ := (h1.eventually_lt_const (show 0 < ε / 4 by linarith)).exists_forall_of_atTop
    obtain ⟨n, hn, y, hy⟩ := exists_near e x (lt_min one_pos (show 0 < ε / 4 by linarith)) N
    exact ⟨n, hN n hn, y, hy⟩
  have hy1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyn : ‖y‖ ≤ ‖x‖ + 1 := by
    have h1 := norm_sub_norm_le (io e n y) x
    rw [(io e n).norm_map] at h1
    linarith
  refine ⟨n + 1, fun m hm => ?_⟩
  have h2 := level_pt' e hm zeroShift z y
  have h3 := level_pt' e (le_refl (n + 1)) zeroShift z y
  have h4 : ∀ m, ‖pp e m zeroShift z x - pp e m zeroShift z (io e n y)‖ ≤ ‖io e n y - x‖ := fun m => by
    rw [← map_sub, norm_sub_rev (io e n y)]
    exact norm_pp_le e m _ z _
  have h5 := h4 m
  have h6 := h4 (n + 1)
  have h7 : pp e m zeroShift z x - pp e (n + 1) zeroShift z x =
      (pp e m zeroShift z x - pp e m zeroShift z (io e n y)) + (pp e m zeroShift z (io e n y) - av e n z y) -
        (pp e (n + 1) zeroShift z (io e n y) - av e n z y) -
          (pp e (n + 1) zeroShift z x - pp e (n + 1) zeroShift z (io e n y)) := by abel
  rw [dist_eq_norm, h7]
  have h8 : 16 * R.lam n * ‖y‖ ≤ 16 * R.lam n * (‖x‖ + 1) :=
    mul_le_mul_of_nonneg_left hyn (by have := R.lam_pos n; linarith)
  refine lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) ?_
  linarith

theorem exists_Pz (z : X) : ∃ A : H →L[ℂ] H, ∀ x, Tendsto (fun n => pp e n zeroShift z x) atTop (𝓝 (A x)) := by
  choose a ha using fun x => cauchySeq_tendsto_of_complete (cauchySeq_pp e z x)
  let A₀ : H →ₗ[ℂ] H :=
    { toFun := a
      map_add' := fun x y => tendsto_nhds_unique (ha (x + y)) (by simpa only [map_add] using (ha x).add (ha y))
      map_smul' := fun s x => tendsto_nhds_unique (ha (s • x)) (by
        simpa only [map_smul, RingHom.id_apply] using (ha x).const_smul s) }
  have hA : ∀ x, ‖A₀ x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul]
    exact le_of_tendsto (ha x).norm (Eventually.of_forall fun n => norm_pp_le e n _ z x)
  exact ⟨A₀.mkContinuous 1 hA, ha⟩

/-- **The projection `P_z`.** -/
noncomputable def Pz (z : X) : H →L[ℂ] H := Classical.choose (exists_Pz e z)

theorem tendsto_Pz (z : X) (x : H) : Tendsto (fun n => pp e n zeroShift z x) atTop (𝓝 (Pz e z x)) :=
  Classical.choose_spec (exists_Pz e z) x

theorem norm_Pz_le (z : X) (x : H) : ‖Pz e z x‖ ≤ ‖x‖ :=
  le_of_tendsto (tendsto_Pz e z x).norm (Eventually.of_forall fun n => norm_pp_le e n _ z x)

/-- (6.3), first estimate. -/
theorem norm_Pz_sub_av_le (n : ℕ) (z : X) (x : (R.st n).lv.E) :
    ‖Pz e z (io e n x) - av e n z x‖ ≤ 8 * R.lam n * ‖x‖ := by
  refine le_of_tendsto ((tendsto_Pz e z (io e n x)).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop (n + 1)] with m hm
  exact level_pt' e hm _ z x

/-- (6.3), second estimate. -/
theorem norm_Pz_sub_le {n m : ℕ} (h : n + 1 ≤ m) (t : Shift) (z : X) (x : (R.st n).lv.E) :
    ‖Pz e z (io e n x) - pp e m t z (io e n x)‖ ≤ 16 * R.lam n * ‖x‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (av e n z x) _).trans ?_
  have h1 := norm_Pz_sub_av_le e n z x
  have h2 := level_pt' e h t z x
  rw [norm_sub_rev] at h2
  linarith

/-- A limit of vectors in the spaces of the `pp n 0 z` belongs to the range of `P_z`. -/
theorem Pz_of_tendsto {z : X} {w : ℕ → H} {y : H} (hw : Tendsto w atTop (𝓝 y))
    (h : ∀ n, pp e n zeroShift z (w n) = w n) : Pz e z y = y := by
  refine tendsto_nhds_unique (tendsto_Pz e z y) ?_
  have h1 : Tendsto (fun n => pp e n zeroShift z (y - w n) + w n) atTop (𝓝 (0 + y)) := by
    refine Tendsto.add ?_ hw
    refine squeeze_zero_norm (fun n => norm_pp_le e n _ z _) ?_
    have h2 := (hw.const_sub y).norm
    rwa [sub_self, norm_zero] at h2
  rw [zero_add] at h1
  refine h1.congr fun n => ?_
  rw [map_sub, h n, sub_add_cancel]

theorem Pz_Pz {a b : X} (hab : a ≤ b) (x : H) : Pz e b (Pz e a x) = Pz e a x :=
  Pz_of_tendsto e (tendsto_Pz e a x) fun n => by
    unfold pp
    rw [pl_apply e n _ _ x, pl_io, selProj_selProj _ (sel_mono _ _ (pt_mono hχ.out le_rfl hab))]

theorem Pz_idem (z : X) (x : H) : Pz e z (Pz e z x) = Pz e z x := Pz_Pz e le_rfl x

theorem inner_Pz (z : X) (x y : H) : inner ℂ (Pz e z x) y = inner ℂ x (Pz e z y) := by
  refine tendsto_nhds_unique ((tendsto_Pz e z x).inner tendsto_const_nhds)
    ((tendsto_const_nhds.inner (tendsto_Pz e z y)).congr fun n => ?_)
  unfold pp
  rw [pl_apply, pl_apply, ← inner_pj, ← inner_pj', inner_selProj]

/-- (6.4). -/
theorem Pz_inner (n : ℕ) (z : X) {x : (R.st n).lv.E}
    (hx : ∀ t, selProj (R.st n).lv.lev (sgn n) (R.pt n t z) x = x) :
    ‖Pz e z (io e n x) - io e n x‖ ≤ 8 * R.lam n * ‖x‖ := by
  have h1 : av e n z x = io e n x := by
    unfold av
    simp only [hx]
    exact io_J e n x
  have h2 := norm_Pz_sub_av_le e n z x
  rwa [h1] at h2

/-- (6.5). -/
theorem Pz_outer (n : ℕ) (z : X) {x : (R.st n).lv.E}
    (hx : ∀ t, selProj (R.st n).lv.lev (sgn n) (R.pt n t z) x = 0) : ‖Pz e z (io e n x)‖ ≤ 8 * R.lam n * ‖x‖ := by
  have h1 : av e n z x = 0 := by
    unfold av
    simp only [hx]
    rw [← norm_eq_zero, (io e (n + 1)).norm_map, (R.sp n).V.norm_map]
    exact le_antisymm (norm_cp_le le_rfl fun _ => norm_zero.le) (norm_nonneg _)
  have h2 := norm_Pz_sub_av_le e n z x
  rwa [h1, sub_zero] at h2

/-- Approximation by a vector of a level with a small error in (6.3). -/
theorem exists_approx (x : H) {ε : ℝ} (hε : 0 < ε) (N : ℕ) : ∃ n ≥ N, ∃ y : (R.st n).lv.E,
    32 * R.lam n * ‖y‖ < ε ∧ ‖io e n y - x‖ < ε := by
  have h1 : Tendsto (fun n => 32 * R.lam n * (‖x‖ + ε)) atTop (𝓝 (32 * 0 * (‖x‖ + ε))) :=
    (R.tendsto_lam.const_mul 32).mul_const _
  rw [mul_zero, zero_mul] at h1
  obtain ⟨N', hN'⟩ := (h1.eventually_lt_const hε).exists_forall_of_atTop
  obtain ⟨n, hn, y, hy⟩ := exists_near e x hε (max N N')
  refine ⟨n, (le_max_left _ _).trans hn, y, lt_of_le_of_lt ?_ (hN' n ((le_max_right _ _).trans hn)), hy⟩
  have h2 := norm_sub_norm_le (io e n y) x
  rw [(io e n).norm_map] at h2
  exact mul_le_mul_of_nonneg_left (by linarith) (by have := R.lam_pos n; linarith)

/-- **Proposition 6.2(a).** -/
theorem continuous_Pz (x : H) : Continuous fun z => Pz e z x := by
  refine continuous_iff_continuousAt.2 fun z => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, -, y, hy1, hy2⟩ := exists_approx e x (show 0 < ε / 3 by linarith) 0
  obtain ⟨t, ht⟩ := exists_shift_const hχ.out (R.st (n + 1)).k (R.st (n + 1)).N z
  filter_upwards [ht] with z' hz'
  have h1 := norm_Pz_sub_le e (le_refl (n + 1)) t z y
  have h2 := norm_Pz_sub_le e (le_refl (n + 1)) t z' y
  have h3 : pp e (n + 1) t z' = pp e (n + 1) t z := congrArg (pl e (n + 1) (sgn (n + 1))) hz'
  rw [h3] at h2
  have h4 := norm_Pz_le e z' (io e n y - x)
  have h5 := norm_Pz_le e z (io e n y - x)
  have h6 : Pz e z' x - Pz e z x = (Pz e z' (io e n y) - pp e (n + 1) t z (io e n y)) -
      (Pz e z (io e n y) - pp e (n + 1) t z (io e n y)) - Pz e z' (io e n y - x) + Pz e z (io e n y - x) := by
    rw [map_sub, map_sub]
    abel
  rw [dist_eq_norm, h6]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)) ?_
  linarith

theorem Pz_bot (x : H) : Pz e ⊥ x = 0 := by
  refine tendsto_nhds_unique (tendsto_Pz e ⊥ x) (tendsto_const_nhds.congr fun n => ?_)
  unfold pp
  rw [pl_apply, show R.pt n zeroShift ⊥ = ⊥ from pt_bot hχ.out _, selProj_eq_zero _ fun g hg => ?_, map_zero]
  have h1 : g = 0 := by
    rw [← (R.st n).lv.lev.sum_pr_apply g]
    exact Finset.sum_eq_zero fun p _ => hg p (not_sel_bot _ p)
  rw [h1, inner_zero_right]

theorem Pz_top (x : H) : Pz e ⊤ x = x := by
  refine tendsto_nhds_unique (tendsto_Pz e ⊤ x) ((tendsto_io_pj e x).congr fun n => ?_)
  unfold pp
  rw [pl_apply, show R.pt n zeroShift ⊤ = ⊤ from pt_top hχ.out _, selProj_of_mem _ fun p hp => absurd (sel_top _ p) hp]

/-! ### The subspaces -/

/-- **The subspace `H_z`**, the range of `P_z`. -/
noncomputable def Hz (z : X) : Submodule ℂ H := (Pz e z).toLinearMap.eqLocus LinearMap.id

theorem mem_Hz {z : X} {x : H} : x ∈ Hz e z ↔ Pz e z x = x := Iff.rfl

theorem Pz_mem (z : X) (x : H) : Pz e z x ∈ Hz e z := Pz_idem e z x

theorem isClosed_Hz (z : X) : IsClosed (Hz e z : Set H) := isClosed_eq (Pz e z).continuous continuous_id

theorem Hz_mono {a b : X} (hab : a ≤ b) : Hz e a ≤ Hz e b := fun x hx => by
  have h1 := Pz_Pz e hab x
  rwa [(mem_Hz e).1 hx] at h1

theorem inner_of_mem {z : X} {x y : H} (hx : x ∈ Hz e z) (hy : Pz e z y = 0) : inner ℂ x y = 0 := by
  rw [← (mem_Hz e).1 hx, inner_Pz, hy, inner_zero_right]

theorem Pz_eq_zero {z : X} {y : H} (hy : ∀ x ∈ Hz e z, inner ℂ x y = 0) : Pz e z y = 0 := by
  have h1 := hy _ (Pz_mem e z (Pz e z y))
  rw [Pz_idem, inner_Pz] at h1
  have h2 := hy _ (Pz_mem e z y)
  rw [inner_Pz] at h2
  have h3 : inner ℂ (Pz e z y) (Pz e z y) = 0 := by rw [inner_Pz, Pz_idem, h2]
  exact inner_self_eq_zero.1 h3

/-- **Proposition 6.2(d).** -/
theorem Hz_mem_Lat (z : X) : Hz e z ∈ Lat e.T := by
  refine ⟨isClosed_Hz e z, fun x hx => ?_⟩
  have h1 : Tendsto (fun n => pp e n zeroShift z x) atTop (𝓝 x) := by
    have h2 := tendsto_Pz e z x
    rwa [(mem_Hz e).1 hx] at h2
  have h5 : Tendsto (fun n => e.st n (pp e n zeroShift z x)) atTop (𝓝 (e.T x)) :=
    ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := H) (F := H)).continuous.tendsto (e.T, x)).comp
      (e.tendsto_T.prodMk_nhds h1)
  refine Pz_of_tendsto e h5 fun n => ?_
  have h3 : e.st n (pp e n zeroShift z x) = io e n ((R.st n).lv.S
      (selProj (R.st n).lv.lev (sgn n) (R.pt n zeroShift z) (pj e n x))) := e.st_self n _
  rw [h3]
  unfold pp
  rw [pl_io, selProj_of_mem _ fun p hp => ?_]
  have h4 := DFunLike.congr_fun ((R.st n).lv.lev.pr_comm p)
    (selProj (R.st n).lv.lev (sgn n) (R.pt n zeroShift z) (pj e n x))
  refine h4.symm.trans ?_
  change (R.st n).lv.S ((R.st n).lv.lev.pr p _) = 0
  rw [selProj_mem (R.st n).lv.lev _ _ p hp, map_zero]

/-- For `a ≰ b` and all large `n` there is no relation `a ⪯_ε b` with `ε = λ_n²`. -/
theorem eventually_not_below {a b : X} (hab : ¬ a ≤ b) : ∀ᶠ n in atTop, ¬ Below χ (R.lam n ^ 2) a b := by
  obtain ⟨i, hi⟩ : ∃ i, χ i b < χ i a := by
    by_contra h
    push Not at h
    exact hab (hχ.out.le a b h)
  have h1 : Tendsto (fun n => R.lam n ^ 2) atTop (𝓝 0) := by
    have h2 := R.tendsto_lam.pow 2
    rwa [zero_pow two_ne_zero] at h2
  have h2 : Tendsto (fun n => ((i : ℝ) + 1) * R.lam n ^ 2) atTop (𝓝 0) := by
    have h3 := h1.const_mul ((i : ℝ) + 1)
    rwa [mul_zero] at h3
  filter_upwards [h1.eventually_lt_const (sub_pos.2 hi), h2.eventually_lt_const one_pos] with n h3 h4 h5
  have h6 := h5 i h4.le
  linarith

/-- **The separating block**: for `a ≰ b` and large `n` there is a block of `E_n` on which `P_a` is almost the identity
and `P_b` is smaller by a factor. -/
theorem exists_sep {a b : X} (hab : ¬ a ≤ b) (N : ℕ) : ∃ n ≥ N, ∃ p, ∀ v : (R.st n).lv.E,
    (R.st n).lv.lev.pr p v = v → v ≠ 0 → ‖Pz e b (io e n v)‖ < ‖Pz e a (io e n v)‖ := by
  obtain ⟨m, hm, hmN⟩ := ((eventually_not_below (R := R) hab).and (eventually_ge_atTop N)).exists
  obtain ⟨t, ht⟩ := exists_shift_max hχ.out (R.st (m + 1)).k (R.st (m + 1)).N b
  have hp : ¬ R.pt (m + 1) zeroShift a ≤ R.pt (m + 1) t b := fun h => hm ((R.sp m).p5 a b _ _ h)
  refine ⟨m + 1, by omega, ⟨(R.pt (m + 1) zeroShift a, R.pt (m + 1) t b), hp⟩, fun v hv hv0 => ?_⟩
  have hv0' : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h1 : ‖Pz e a (io e (m + 1) v) - io e (m + 1) v‖ ≤ 8 * R.lam (m + 1) * ‖v‖ := by
    refine Pz_inner e (m + 1) a fun s => selProj_of_mem _ (sel_mono _ _
      (pt_mono hχ.out (show zeroShift ≤ s from s.2.1) le_rfl) (lower_le_sel _ _ _ fun q hq => ?_))
    rw [← hv]
    exact (R.st (m + 1)).lv.lev.pr_ne (fun h => hq (by rw [h]; exact le_rfl)) v
  have h2 : ∀ s, ‖selProj (R.st (m + 1)).lv.lev (sgn (m + 1)) (R.pt (m + 1) s b) v‖ ≤
      (1 - (R.st (m + 1)).gap) * ‖v‖ := fun s => by
    refine (R.st (m + 1)).gap_le _ _ _ ?_ v hv
    cases sgn (m + 1)
    · exact fun h => hp (le_trans (show R.pt (m + 1) zeroShift a ≤ R.pt (m + 1) s b from h) (ht s))
    · exact fun h => (show ¬ R.pt (m + 1) s b ≤ R.pt (m + 1) t b from h) (ht s)
  have h3 : ‖av e (m + 1) b v‖ ≤ (1 - (R.st (m + 1)).gap) * ‖v‖ := by
    unfold av
    rw [(io e (m + 1 + 1)).norm_map, (R.sp (m + 1)).V.norm_map]
    exact norm_cp_le ((norm_nonneg _).trans (h2 zeroShift)) fun i => h2 _
  have h4 := norm_Pz_sub_av_le e (m + 1) b v
  have h5 := norm_sub_norm_le (Pz e b (io e (m + 1) v)) (av e (m + 1) b v)
  have h6 := norm_sub_norm_le (io e (m + 1) v) (Pz e a (io e (m + 1) v))
  rw [norm_sub_rev, (io e (m + 1)).norm_map] at h6
  have h7 : 24 * R.lam (m + 1) * ‖v‖ ≤ (R.st (m + 1)).gap * ‖v‖ :=
    mul_le_mul_of_nonneg_right (R.st (m + 1)).lam_gap hv0'.le
  have h8 : 0 < R.lam (m + 1) * ‖v‖ := mul_pos (R.lam_pos _) hv0'
  linarith

/-- **Proposition 6.2(b).** -/
theorem le_of_Hz_le {a b : X} (h : Hz e a ≤ Hz e b) : a ≤ b := by
  by_contra hab
  obtain ⟨n, -, p, hp⟩ := exists_sep e hab 0
  have hv0 : (R.st n).lv.v p ≠ 0 := by
    have h1 := (R.st n).lv.lev.li.ne_zero (p, ⟨0, (R.st n).lv.lev.pos⟩)
    exact h1
  have h1 := hp ((R.st n).lv.v p) (by rw [(R.st n).lv.lev.pr_v, ite_eq_left rfl]) hv0
  refine not_le_of_gt h1 ?_
  have h2 : Pz e a (Pz e b (io e n ((R.st n).lv.v p))) = Pz e a (io e n ((R.st n).lv.v p)) := by
    refine ext_inner_left ℂ fun u => ?_
    rw [← inner_Pz, ← inner_Pz, (mem_Hz e).1 (h (Pz_mem e a u)), inner_Pz]
  rw [← h2]
  exact norm_Pz_le e a _

theorem Run.le_d (R : Run χ Sig ζ) (n : ℕ) : n ≤ (R.st n).lv.d := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact lt_of_le_of_lt ih (R.sp n).dim

/-- **Proposition 6.2(c).** -/
theorem not_finiteDimensional_Hz {a b : X} (hab : a < b) : ¬ FiniteDimensional ℂ ↥(Hz e b ⊓ (Hz e a)ᗮ) := by
  intro hfin
  obtain ⟨n, hn, p, hp⟩ := exists_sep e (not_le_of_gt hab) (Module.finrank ℂ ↥(Hz e b ⊓ (Hz e a)ᗮ) + 1)
  have hmem : ∀ x, Pz e b x - Pz e a x ∈ Hz e b ⊓ (Hz e a)ᗮ := fun x =>
    ⟨Submodule.sub_mem _ (Pz_mem e b x) (Hz_mono e hab.le (Pz_mem e a x)), fun u hu => by
      have h1 : Pz e b u = u := Hz_mono e hab.le hu
      have h2 : Pz e a u = u := hu
      rw [inner_sub_right, ← inner_Pz e b, ← inner_Pz e a, h1, h2, sub_self]⟩
  let B : Submodule ℂ (R.st n).lv.E := ((R.st n).lv.lev.pr p).toLinearMap.eqLocus LinearMap.id
  let f : B →ₗ[ℂ] ↥(Hz e b ⊓ (Hz e a)ᗮ) :=
    (((Pz e b - Pz e a).toLinearMap.comp (io e n).toLinearMap).codRestrict _ fun x => hmem _).comp B.subtype
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun v hv => by
    by_contra hv0
    have h1 := hp v v.2 fun h => hv0 (Subtype.ext h)
    have h2 : Pz e b (io e n v) - Pz e a (io e n v) = 0 := congrArg Subtype.val hv
    rw [sub_eq_zero.1 h2] at h1
    exact lt_irrefl _ h1
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have h2 : (R.st n).lv.d ≤ Module.finrank ℂ B := by
    let g : Fin (R.st n).lv.d → B := fun l => ⟨((R.st n).lv.S ^ (l : ℕ)) ((R.st n).lv.v p), by
      change (R.st n).lv.lev.pr p _ = _
      rw [(R.st n).lv.lev.pr_pow, ite_eq_left rfl]
      rfl⟩
    have h3 : LinearIndependent ℂ g := by
      refine LinearIndependent.of_comp B.subtype ?_
      exact (R.st n).lv.lev.li.comp (fun l => (p, l)) fun l l' h => (Prod.ext_iff.1 h).2
    have h4 := h3.fintype_card_le_finrank
    rwa [Fintype.card_fin] at h4
  have h3 := R.le_d n
  omega

end Levels

end FinInv.CompLat
