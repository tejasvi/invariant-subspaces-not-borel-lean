import FinInv.SpecTreeHyp
import FinInv.TreeUpper
import FinInv.ContLatAWeak

/-!
# The operators with a hyperinvariant subspace form an analytic set

`hyp_upper : stmt_hyp_upper` of `FinInv/SpecTreeHyp.lean`. This belongs to T. S. Tomar, "Operators with invariant
subspaces do not form a Borel set", Section 9. The set-up is that of `FinInv/TreeUpper.lean`.

* `hasHyp_iff`: `T` has a nontrivial hyperinvariant subspace if and only if there are `v, w ≠ 0` with `⟨w, B v⟩ = 0` for
  all `B` with `‖B‖ ≤ 1` that commute with `T`. The subspace is the closure of the set of all vectors `B v`, where `B`
  commutes with `T`.
* `weak_op`: let `‖B_n‖ ≤ 1`. Along an ultrafilter the operators `B_n` have a limit `B` with `‖B‖ ≤ 1` for the weak
  operator topology. `lim_inner`: if moreover `x_n → x` and `z_n → z`, then `⟨B_n x_n, z_n⟩ → ⟨B x, z⟩`.
* `Q4 R`: the space of all `(u, u', v, w)`, where `u` and `u'` are the columns of operators with norm at most `R`.
  `Adj R`: the second operator is the adjoint of the first one. `isClosed_adj`: this is a closed set.
* `Gj R j`: the points of `Adj R` for which there is `B` with `‖B‖ ≤ 1` that commutes with the first operator `T` and
  satisfies `|⟨w, B v⟩| ≥ 1/(j+1)`. `isClosed_gj`: this is a closed set. If the points `(T_n, T_n*, v_n, w_n)`
  converge and the operators `B_n` belong to them, then a weak limit `B` of the `B_n` belongs to the limit point:
  `⟨B_n T_n x, z⟩ → ⟨B T x, z⟩` and `⟨T_n B_n x, z⟩ = ⟨B_n x, T_n* z⟩ → ⟨B x, T* z⟩`. Here the convergence of the
  adjoints is used.
* `hyp_upper`: so the points with the property in `hasHyp_iff` form a Borel set in a Polish space, and its image is the
  set of the operators in question with `‖T‖ ≤ R`. The whole set is the union over `R ∈ ℕ`.

In the paper there are orthogonal projections in place of the vectors `v, w`, and the compactness of the unit ball for
the weak operator topology is used in place of the ultrafilter.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Tree.Hyp

open ISP FinInv.CompLat MeasureTheory Filter Topology Classical

/-! ### The description by vectors -/

/-- **Hyperinvariant subspaces** in terms of pairs of vectors. -/
theorem hasHyp_iff (T : ell2 →L[ℂ] ell2) : T ∈ HasHyp ↔ ∃ v w : ell2, v ≠ 0 ∧ w ≠ 0 ∧
    ∀ B : ell2 →L[ℂ] ell2, ‖B‖ ≤ 1 → B * T = T * B → inner ℂ w (B v) = (0 : ℂ) := by
  constructor
  · rintro ⟨M, hM, h0, h1, h⟩
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff M).1 h0
    have h2 : Mᗮ ≠ ⊥ := fun h => h1 (by
      have h3 := (Submodule.topologicalClosure_eq_top_iff (K := M)).2 h
      rwa [IsClosed.submodule_topologicalClosure_eq hM] at h3)
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 h2
    exact ⟨v, w, hv0, hw0, fun B _ hB => (Submodule.mem_orthogonal' _ _).1 hw _ (h B hB v hv)⟩
  · rintro ⟨v, w, hv, hw, h⟩
    -- all operators that commute with `T`
    have h' : ∀ B : ell2 →L[ℂ] ell2, B * T = T * B → inner ℂ w (B v) = (0 : ℂ) := fun B hB => by
      have ha : 0 < ‖B‖ + 1 := by positivity
      obtain ⟨a, haa⟩ : ∃ a : ℂ, a = ((‖B‖ + 1 : ℝ) : ℂ) := ⟨_, rfl⟩
      have ha0 : a ≠ 0 := haa ▸ Complex.ofReal_ne_zero.2 ha.ne'
      have han : ‖a‖ = ‖B‖ + 1 := by rw [haa, Complex.norm_real, Real.norm_of_nonneg ha.le]
      have h1 := h (a⁻¹ • B) (by
        rw [norm_smul, norm_inv, han, inv_mul_le_iff₀ ha]
        linarith) (by rw [smul_mul_assoc, mul_smul_comm, hB])
      rw [_root_.smul_apply, inner_smul_right] at h1
      exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero ha0)
    let K : Submodule ℂ ell2 := {
      carrier := {y | ∃ B : ell2 →L[ℂ] ell2, B * T = T * B ∧ B v = y}
      zero_mem' := ⟨0, by rw [zero_mul, mul_zero], rfl⟩
      add_mem' := by
        rintro _ _ ⟨B, hB, rfl⟩ ⟨C, hC, rfl⟩
        exact ⟨B + C, by rw [add_mul, mul_add, hB, hC], rfl⟩
      smul_mem' := by
        rintro c _ ⟨B, hB, rfl⟩
        exact ⟨c • B, by rw [smul_mul_assoc, mul_smul_comm, hB], rfl⟩ }
    have hmem : ∀ y, y ∈ K ↔ ∃ B : ell2 →L[ℂ] ell2, B * T = T * B ∧ B v = y := fun _ => Iff.rfl
    have hKv : v ∈ K := (hmem v).2 ⟨1, by rw [one_mul, mul_one], rfl⟩
    have hKw : K.topologicalClosure ≤ (Submodule.span ℂ {w})ᗮ := by
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
      rintro _ ⟨B, hB, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (h' B hB)
    refine ⟨K.topologicalClosure, K.isClosed_topologicalClosure, fun h0 => ?_, fun h1 => ?_, fun B hB x hx => ?_⟩
    · exact hv ((Submodule.mem_bot ℂ).1 (h0 ▸ K.le_topologicalClosure hKv))
    · have h2 : w ∈ (Submodule.span ℂ {w})ᗮ := hKw (h1 ▸ Submodule.mem_top)
      exact hw (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 h2))
    · have hK : K ≤ K.comap B.toLinearMap := by
        rintro _ ⟨C, hC, rfl⟩
        exact (hmem (B (C v))).2 ⟨B * C, by rw [mul_assoc, hC, ← mul_assoc, hB, mul_assoc], rfl⟩
      have h2 : K.topologicalClosure ≤ K.topologicalClosure.comap B.toLinearMap :=
        Submodule.topologicalClosure_minimal _ (hK.trans (Submodule.comap_mono K.le_topologicalClosure))
          (K.isClosed_topologicalClosure.preimage B.continuous)
      exact h2 hx

/-! ### Weak limits of operators -/

/-- **A weak limit** of contractions along an ultrafilter. -/
theorem weak_op (U : Ultrafilter ℕ) {S : ℕ → ell2 →L[ℂ] ell2} (hS : ∀ n, ‖S n‖ ≤ 1) :
    ∃ B : ell2 →L[ℂ] ell2, ‖B‖ ≤ 1 ∧
      ∀ x z, Tendsto (fun n => (inner ℂ (S n x) z : ℂ)) (U : Filter ℕ) (𝓝 (inner ℂ (B x) z)) := by
  have hSx : ∀ x n, ‖S n x‖ ≤ ‖x‖ := fun x n => by
    have h := (S n).le_of_opNorm_le (hS n) x
    rwa [one_mul] at h
  choose g hg using fun x => FinInv.ContLat.exists_weak_limit U (y := fun n => S n x) (hSx x)
  have hadd : ∀ x y, g (x + y) = g x + g y := fun x y => ext_inner_right ℂ fun z => by
    rw [inner_add_left]
    refine tendsto_nhds_unique (hg (x + y) z) (((hg x z).add (hg y z)).congr fun n => ?_)
    rw [map_add, inner_add_left]
  have hsmul : ∀ (c : ℂ) x, g (c • x) = c • g x := fun c x => ext_inner_right ℂ fun z => by
    rw [inner_smul_left]
    refine tendsto_nhds_unique (hg (c • x) z) (((hg x z).const_mul _).congr fun n => ?_)
    rw [map_smul, inner_smul_left]
  have hnorm : ∀ x, ‖g x‖ ≤ 1 * ‖x‖ := fun x => by
    have h := FinInv.ContLat.norm_sub_le_of_weak U (x := (0 : ell2)) (hg x) (r := ‖x‖)
      (Eventually.of_forall fun n => by
        rw [zero_sub, norm_neg]
        exact hSx x n)
    rwa [zero_sub, norm_neg, ← one_mul ‖x‖] at h
  let G : ell2 →ₗ[ℂ] ell2 := {
    toFun := g
    map_add' := hadd
    map_smul' := hsmul }
  exact ⟨G.mkContinuous 1 hnorm, G.mkContinuous_norm_le zero_le_one hnorm, hg⟩

/-- Weak convergence of the operators and convergence of the vectors. -/
theorem lim_inner {U : Filter ℕ} {S : ℕ → ell2 →L[ℂ] ell2} (hS : ∀ n, ‖S n‖ ≤ 1) {B : ell2 →L[ℂ] ell2}
    (hB : ∀ x z, Tendsto (fun n => (inner ℂ (S n x) z : ℂ)) U (𝓝 (inner ℂ (B x) z))) {x z : ell2} {x' z' : ℕ → ell2}
    (hx : Tendsto x' U (𝓝 x)) (hz : Tendsto z' U (𝓝 z)) :
    Tendsto (fun n => (inner ℂ (S n (x' n)) (z' n) : ℂ)) U (𝓝 (inner ℂ (B x) z)) := by
  have hSx : ∀ n y, ‖S n y‖ ≤ ‖y‖ := fun n y => by
    have h := (S n).le_of_opNorm_le (hS n) y
    rwa [one_mul] at h
  have h1 : Tendsto (fun n => ‖x' n - x‖ * ‖z' n‖ + ‖x‖ * ‖z' n - z‖) U (𝓝 0) := by
    have h2 := ((tendsto_iff_norm_sub_tendsto_zero.1 hx).mul hz.norm).add
      ((tendsto_iff_norm_sub_tendsto_zero.1 hz).const_mul ‖x‖)
    rwa [zero_mul, mul_zero, add_zero] at h2
  have h3 : Tendsto (fun n => (inner ℂ (S n (x' n - x)) (z' n) + inner ℂ (S n x) (z' n - z) : ℂ)) U (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) h1
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hSx n _) (norm_nonneg _))
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hSx n _) (norm_nonneg _))
  have h4 := h3.add (hB x z)
  rw [zero_add] at h4
  refine h4.congr fun n => ?_
  rw [map_sub, inner_sub_left, inner_sub_right]
  ring

/-! ### Operators and their adjoints -/

theorem eq_of_eb {x y : ell2} (h : ∀ i, inner ℂ (eb i) x = (inner ℂ (eb i) y : ℂ)) : x = y := by
  refine eb.repr.injective (lp.ext (funext fun i => ?_))
  rw [eb.repr_apply_apply, eb.repr_apply_apply]
  exact h i

/-- The space of the points `(u, u', v, w)`. -/
abbrev Q4 (R : ℝ) : Type := Col R × Col R × ell2 × ell2

/-- The second operator is the adjoint of the first one. -/
def Adj (R : ℝ) : Set (Q4 R) :=
  {y | ∀ i j : ℕ, (inner ℂ (y.1.1 j) (eb i) : ℂ) = inner ℂ (eb j) (y.2.1.1 i)}

theorem isClosed_adj (R : ℝ) : IsClosed (Adj R) := by
  have h1 : ∀ j, Continuous fun y : Q4 R => y.1.1 j := fun j =>
    (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
  have h2 : ∀ i, Continuous fun y : Q4 R => y.2.1.1 i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have h3 : Adj R = ⋂ i : ℕ, ⋂ j : ℕ, {y : Q4 R | (inner ℂ (y.1.1 j) (eb i) : ℂ) = inner ℂ (eb j) (y.2.1.1 i)} := by
    ext y
    rw [Set.mem_iInter]
    refine forall_congr' fun i => ?_
    rw [Set.mem_iInter]
    rfl
  rw [h3]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((h1 j).inner continuous_const) (continuous_const.inner (h2 i))

theorem adj_eq {R : ℝ} {y : Q4 R} (hy : y ∈ Adj R) (x z : ell2) :
    (inner ℂ (op y.1 x) z : ℂ) = inner ℂ x (op y.2.1 z) := by
  have h1 : op y.2.1 = ContinuousLinearMap.adjoint (op y.1) := ext_basis fun i => eq_of_eb fun j => by
    rw [ContinuousLinearMap.adjoint_inner_right, op_eb, op_eb]
    exact (hy i j).symm
  rw [h1, ContinuousLinearMap.adjoint_inner_right]

/-! ### The closed sets -/

/-- The points of `Adj R` for which there is `B` with `‖B‖ ≤ 1` that commutes with the first operator and satisfies
`|⟨w, B v⟩| ≥ 1/(j+1)`. -/
def Gj (R : ℝ) (j : ℕ) : Set (Q4 R) :=
  {y | y ∈ Adj R ∧ ∃ B : ell2 →L[ℂ] ell2, ‖B‖ ≤ 1 ∧ B * op y.1 = op y.1 * B ∧
    1 / ((j : ℝ) + 1) ≤ ‖(inner ℂ (B y.2.2.1) y.2.2.2 : ℂ)‖}

/-- **The sets `Gj` are closed.** -/
theorem isClosed_gj (R : ℝ) (j : ℕ) : IsClosed (Gj R j) := by
  refine IsSeqClosed.isClosed fun y y₀ hy hlim => ?_
  have hy0 : y₀ ∈ Adj R := (isClosed_adj R).mem_of_tendsto hlim (Eventually.of_forall fun n => (hy n).1)
  have hyB : ∀ n, ∃ B : ell2 →L[ℂ] ell2, ‖B‖ ≤ 1 ∧ B * op (y n).1 = op (y n).1 * B ∧
      1 / ((j : ℝ) + 1) ≤ ‖(inner ℂ (B (y n).2.2.1) (y n).2.2.2 : ℂ)‖ := fun n => (hy n).2
  choose S hS1 hS2 hS3 using hyB
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, U = hyperfilter ℕ := ⟨_, rfl⟩
  have hUt : (U : Filter ℕ) ≤ atTop := hU ▸ Nat.hyperfilter_le_atTop
  have hlimU := hlim.mono_left hUt
  obtain ⟨B, hB1, hB2⟩ := weak_op U hS1
  -- the operators and their adjoints converge strongly
  have h1 : ∀ x, Tendsto (fun n => op (y n).1 x) (U : Filter ℕ) (𝓝 (op y₀.1 x)) := fun x =>
    ((continuous_op (Y := Q4 R) (c := fun y => y.1) (g := fun _ => x) continuous_fst continuous_const).tendsto y₀).comp
      hlimU
  have h2 : ∀ x, Tendsto (fun n => op (y n).2.1 x) (U : Filter ℕ) (𝓝 (op y₀.2.1 x)) := fun x =>
    ((continuous_op (Y := Q4 R) (c := fun y => y.2.1) (g := fun _ => x) (continuous_fst.comp continuous_snd)
      continuous_const).tendsto y₀).comp hlimU
  have h3 : Tendsto (fun n => (y n).2.2.1) (U : Filter ℕ) (𝓝 y₀.2.2.1) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto y₀).comp hlimU
  have h4 : Tendsto (fun n => (y n).2.2.2) (U : Filter ℕ) (𝓝 y₀.2.2.2) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto y₀).comp hlimU
  refine ⟨hy0, B, hB1, ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun z => ?_, ?_⟩
  · change (inner ℂ (B (op y₀.1 x)) z : ℂ) = inner ℂ (op y₀.1 (B x)) z
    rw [adj_eq hy0]
    refine tendsto_nhds_unique (lim_inner hS1 hB2 (h1 x) (tendsto_const_nhds (x := z)))
      ((lim_inner hS1 hB2 (tendsto_const_nhds (x := x)) (h2 z)).congr fun n => ?_)
    rw [← adj_eq (hy n).1]
    have h5 : S n (op (y n).1 x) = op (y n).1 (S n x) := DFunLike.congr_fun (hS2 n) x
    rw [h5]
  · exact ge_of_tendsto (lim_inner hS1 hB2 h3 h4).norm (Eventually.of_forall hS3)

/-- The points for a hyperinvariant subspace. -/
def Hyp4 (R : ℝ) : Set (Q4 R) := Adj R ∩ ({y | y.2.2.1 ≠ 0} ∩ ({y | y.2.2.2 ≠ 0} ∩ (⋃ j, Gj R j)ᶜ))

theorem measurable_hyp4 (R : ℝ) : @MeasurableSet _ (borel (Q4 R)) (Hyp4 R) := by
  let _ : MeasurableSpace (Q4 R) := borel (Q4 R)
  have _ : BorelSpace (Q4 R) := ⟨rfl⟩
  have h1 : IsOpen {y : Q4 R | y.2.2.1 ≠ 0} :=
    isOpen_ne_fun (continuous_fst.comp (continuous_snd.comp continuous_snd)) continuous_const
  have h2 : IsOpen {y : Q4 R | y.2.2.2 ≠ 0} :=
    isOpen_ne_fun (continuous_snd.comp (continuous_snd.comp continuous_snd)) continuous_const
  exact (isClosed_adj R).measurableSet.inter (h1.measurableSet.inter (h2.measurableSet.inter
    (MeasurableSet.iUnion fun j => (isClosed_gj R j).measurableSet).compl))

theorem measurable_qn4 (R : ℝ) : @MeasurableSet _ (borel (Q4 R)) {y | op y.1 ∈ QN} := by
  have h1 : Continuous fun y : Q4 R => ((y.1, y.2.2.1, y.2.2.2) : Trp R) :=
    continuous_fst.prodMk ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have h2 : {y : Q4 R | op y.1 ∈ QN} = (fun y : Q4 R => ((y.1, y.2.2.1, y.2.2.2) : Trp R)) ⁻¹' Qn3 R :=
    Set.ext fun y => qn_iff (op y.1)
  rw [h2]
  exact h1.borel_measurable (measurable_qn3 R)

/-- **The image** of a Borel set. -/
theorem analytic_image4 {R : ℝ} {s : Set (Q4 R)} (hs : @MeasurableSet _ (borel (Q4 R)) s) :
    @AnalyticSet _ sot ((fun y : Q4 R => op y.1) '' s) := by
  have _ := polish_ell2
  have _ : PolishSpace (Col R) := (isClosed_col R).polishSpace
  let _ : MeasurableSpace (Q4 R) := borel (Q4 R)
  have _ : BorelSpace (Q4 R) := ⟨rfl⟩
  have h1 : AnalyticSet s := MeasurableSet.analyticSet hs
  have h2 : @Continuous _ _ _ sot fun y : Q4 R => op y.1 :=
    continuous_induced_rng.2 (continuous_pi fun x => continuous_op continuous_fst continuous_const)
  exact image_aux sot h1 h2

theorem image_hyp4 (R : ℝ) (N : Set (ell2 →L[ℂ] ell2)) :
    (fun y : Q4 R => op y.1) '' (Hyp4 R ∩ {y | op y.1 ∈ N}) = HasHyp ∩ N ∩ {T | ‖T‖ ≤ R} := by
  ext T
  constructor
  · rintro ⟨y, ⟨⟨h0, h1, h2, h3⟩, h4⟩, rfl⟩
    refine ⟨⟨(hasHyp_iff _).2 ⟨_, _, h1, h2, fun B hB hBT => ?_⟩, h4⟩, norm_op_le _⟩
    by_contra h5
    have h6 : 0 < ‖(inner ℂ (B y.2.2.1) y.2.2.2 : ℂ)‖ := by
      rw [norm_inner_symm]
      exact norm_pos_iff.2 h5
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt h6
    exact h3 (Set.mem_iUnion.2 ⟨j, h0, B, hB, hBT, hj.le⟩)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨v, w, h4, h5, h6⟩ := (hasHyp_iff T).1 h1
    let c : Col R := ⟨fun j => T (eb j), T, h3, fun _ => rfl⟩
    let c' : Col R := ⟨fun j => ContinuousLinearMap.adjoint T (eb j), ContinuousLinearMap.adjoint T, by
      rw [LinearIsometryEquiv.norm_map]
      exact h3, fun _ => rfl⟩
    have h7 : op c = T := ext_basis fun j => op_eb c j
    refine ⟨(c, c', v, w), ⟨⟨fun i j => ?_, h4, h5, fun h8 => ?_⟩, ?_⟩, h7⟩
    · change (inner ℂ (T (eb j)) (eb i) : ℂ) = inner ℂ (eb j) (ContinuousLinearMap.adjoint T (eb i))
      rw [ContinuousLinearMap.adjoint_inner_right]
    · obtain ⟨j, -, B, hB, hBT, h9⟩ := Set.mem_iUnion.1 h8
      have h10 : B * T = T * B := h7 ▸ hBT
      have h11 : (inner ℂ w (B v) : ℂ) = 0 := h6 B hB h10
      change 1 / ((j : ℝ) + 1) ≤ ‖(inner ℂ (B v) w : ℂ)‖ at h9
      rw [norm_inner_symm, h11, norm_zero] at h9
      exact absurd h9 (not_le.2 Nat.one_div_pos_of_nat)
    · change op c ∈ N
      rw [h7]
      exact h2

/-- **The upper bound** for hyperinvariant subspaces. -/
theorem hyp_upper : stmt_hyp_upper := by
  have h1 : ∀ R : ℝ, @AnalyticSet _ sot (HasHyp ∩ {T | ‖T‖ ≤ R}) := fun R => by
    have h2 := analytic_image4 (measurable_hyp4 R)
    have h3 := image_hyp4 R Set.univ
    rw [show {y : Q4 R | op y.1 ∈ Set.univ} = Set.univ from rfl, Set.inter_univ, Set.inter_univ] at h3
    rwa [h3] at h2
  have h2 : ∀ R : ℝ, @AnalyticSet _ sot (HasHyp ∩ QN ∩ {T | ‖T‖ ≤ R}) := fun R => by
    have h3 := analytic_image4 (@MeasurableSet.inter _ (borel (Q4 R)) _ _ (measurable_hyp4 R) (measurable_qn4 R))
    rwa [image_hyp4 R QN] at h3
  have h3 : ∀ N : Set (ell2 →L[ℂ] ell2), N = ⋃ n : ℕ, N ∩ {T | ‖T‖ ≤ (n : ℝ)} := fun N => by
    ext T
    rw [Set.mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨n, h⟩ => h.1⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖T‖
    exact ⟨n, h, hn⟩
  refine ⟨?_, ?_, fun R => ⟨h1 R, h2 R⟩⟩
  · rw [h3 HasHyp]
    exact union_aux sot fun n => h1 n
  · rw [h3 (HasHyp ∩ QN)]
    exact union_aux sot fun n => h2 n

end FinInv.Tree.Hyp
