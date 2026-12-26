import FinInv.SpecTreeUp
import FinInv.ContLatBSep
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# The operators with an invariant subspace form an analytic set

`upper : stmt_upper` and `coarser : stmt_coarser` of `FinInv/SpecTreeUp.lean`. This belongs to T. S. Tomar, "Operators
with invariant subspaces do not form a Borel set", Section 9.

The paper uses pairs `(T, P)` of an operator and an orthogonal projection. Here pairs of vectors are used:

* `hasInv_iff`: `T` has a nontrivial closed invariant subspace if and only if there are `v, w ≠ 0` with
  `⟨w, T^k v⟩ = 0` for all `k`. The subspace is the closed linear span of the vectors `T^k v`.
* `qn_iff`: `T` is quasinilpotent if and only if for every `m` there is `k ≥ 1` with `‖T^k‖ ≤ (m+1)^{-k}`.
* `Col R`: the sequences `(T e_j)_j`, `‖T‖ ≤ R`, in the space of all sequences in `ℓ²`. `isClosed_col`: this is a
  closed set. If `‖T_n‖ ≤ R` and `T_n e_j` converges for all `j`, then `T_n x` converges for all `x`
  (`cauchy_of_basis`). So `Col R` is a Polish space.
* `op u`: the operator with the columns `u`. `continuous_op`: the vector `T x` depends continuously on the columns of
  `T` and on `x`.
* `upper`: for every `R` the triples `(u, v, w)` with the property in `hasInv_iff` form a Borel set in a Polish space,
  and its image is the set of the operators in question with `‖T‖ ≤ R`. The whole set is the union over `R ∈ ℕ`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Tree

open ISP FinInv.CompLat MeasureTheory Filter Topology Classical

/-- **The three topologies.** -/
theorem coarser : stmt_coarser := by
  constructor
  · refine continuous_iff_le_induced.1 (continuous_pi fun x => ?_)
    exact (ContinuousLinearMap.apply ℂ ell2 x).continuous
  · refine continuous_iff_le_induced.1 ?_
    refine @continuous_pi _ _ _ sot _ _ fun p => ?_
    have h1 : @Continuous _ _ sot _ fun T : ell2 →L[ℂ] ell2 => T p.1 :=
      @Continuous.comp _ _ _ sot _ _ _ _ (continuous_apply p.1) continuous_induced_dom
    have h2 : Continuous fun x : ell2 => (inner ℂ p.2 x : ℂ) := continuous_const.inner continuous_id
    exact @Continuous.comp _ _ _ sot _ _ _ _ h2 h1

/-! ### Two descriptions -/

/-- **Invariant subspaces** in terms of pairs of vectors. -/
theorem hasInv_iff (T : ell2 →L[ℂ] ell2) :
    T ∈ HasInv ↔ ∃ v w : ell2, v ≠ 0 ∧ w ≠ 0 ∧ ∀ k : ℕ, inner ℂ w ((T ^ k) v) = (0 : ℂ) := by
  constructor
  · rintro ⟨M, hM, h0, h1⟩
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff M).1 h0
    have h2 : Mᗮ ≠ ⊥ := fun h => h1 (by
      have h3 := (Submodule.topologicalClosure_eq_top_iff (K := M)).2 h
      rwa [IsClosed.submodule_topologicalClosure_eq hM.1] at h3)
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 h2
    have h3 : ∀ k : ℕ, (T ^ k) v ∈ M := fun k => by
      induction k with
      | zero => exact hv
      | succ k ih =>
        rw [pow_succ']
        exact hM.2 _ ih
    exact ⟨v, w, hv0, hw0, fun k => (Submodule.mem_orthogonal' _ _).1 hw _ (h3 k)⟩
  · rintro ⟨v, w, hv, hw, h⟩
    let K : Submodule ℂ ell2 := Submodule.span ℂ (Set.range fun k : ℕ => (T ^ k) v)
    have hK : K ≤ K.comap T.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      refine Submodule.subset_span ⟨k + 1, ?_⟩
      change (T ^ (k + 1)) v = T ((T ^ k) v)
      rw [pow_succ']
      rfl
    have hw' : K.topologicalClosure ≤ (Submodule.span ℂ {w})ᗮ := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (Submodule.isClosed_orthogonal _)
      rintro _ ⟨k, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (h k)
    refine ⟨K.topologicalClosure, ⟨K.isClosed_topologicalClosure, fun x hx => ?_⟩, fun h0 => ?_, fun h1 => ?_⟩
    · have h2 : K.topologicalClosure ≤ K.topologicalClosure.comap T.toLinearMap :=
        Submodule.topologicalClosure_minimal _ (hK.trans (Submodule.comap_mono K.le_topologicalClosure))
          (K.isClosed_topologicalClosure.preimage T.continuous)
      exact h2 hx
    · refine hv ((Submodule.mem_bot ℂ).1 (h0 ▸ K.le_topologicalClosure (Submodule.subset_span ⟨0, rfl⟩)))
    · have h2 : w ∈ (Submodule.span ℂ {w})ᗮ := hw' (h1 ▸ Submodule.mem_top)
      exact hw (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 h2))

/-- **Quasinilpotent operators** in terms of the norms of the powers. -/
theorem qn_iff (T : ell2 →L[ℂ] ell2) :
    T ∈ QN ↔ ∀ m : ℕ, ∃ k : ℕ, ‖T ^ (k + 1)‖ ≤ (1 / ((m : ℝ) + 1)) ^ (k + 1) := by
  have _ : Nontrivial ell2 := ⟨⟨HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ell2) 0, 0,
    (HilbertBasis.orthonormal _).ne_zero 0⟩⟩
  constructor
  · intro h m
    have h0 : spectralRadius ℂ T = 0 := by
      rw [spectralRadius_eq_of_unital, show spectrum ℂ T = {0} from h]
      simp
    have h1 := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius T
    rw [h0] at h1
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h2 : (0 : ENNReal) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) := ENNReal.ofReal_pos.2 hm
    obtain ⟨n, hn, hn0⟩ := ((h1.eventually_lt_const h2).and (eventually_gt_atTop 0)).exists
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    refine ⟨k, ?_⟩
    have h3 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h4 := ENNReal.rpow_le_rpow hn.le h3.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel h3.ne', ENNReal.rpow_one, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow hm.le] at h4
    have h5 : ENNReal.ofReal ‖T ^ (k + 1)‖ ≤ ENNReal.ofReal ((1 / ((m : ℝ) + 1)) ^ (k + 1)) := by
      rwa [ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h5
  · intro h
    have key : ∀ z ∈ spectrum ℂ T, z = 0 := fun z hz => by
      have h1 : ∀ m : ℕ, ‖z‖ ≤ 1 / ((m : ℝ) + 1) := fun m => by
        obtain ⟨k, hk⟩ := h m
        have h2 : z ^ (k + 1) ∈ spectrum ℂ (T ^ (k + 1)) := spectrum.pow_mem_pow T (k + 1) hz
        have h3 := (spectrum.norm_le_norm_of_mem h2).trans hk
        rw [norm_pow] at h3
        exact (pow_le_pow_iff_left₀ (norm_nonneg z) (by positivity) (Nat.succ_ne_zero k)).1 h3
      exact norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) h1)
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, key⟩
    obtain ⟨z, hz⟩ := spectrum.nonempty T
    exact key z hz ▸ hz

/-! ### The columns of an operator -/

/-- The standard basis of `ℓ²`. -/
noncomputable def eb : HilbertBasis ℕ ℂ ell2 := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ell2)

/-- **Convergence on the basis** implies convergence for all vectors, for bounded sequences. -/
theorem cauchy_of_basis {R : ℝ} {T : ℕ → ell2 →L[ℂ] ell2} (hT : ∀ n, ‖T n‖ ≤ R)
    (h : ∀ j, CauchySeq fun n => T n (eb j)) (x : ell2) : CauchySeq fun n => T n x := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (hT 0)
  let M : Submodule ℂ ell2 := {
    carrier := {x | CauchySeq fun n => T n x}
    zero_mem' := by
      change CauchySeq fun n => T n 0
      simp only [map_zero]
      exact cauchySeq_const 0
    add_mem' := fun {x y} hx hy => by
      change CauchySeq fun n => T n (x + y)
      simp only [map_add]
      exact CauchySeq.add hx hy
    smul_mem' := fun c x hx => by
      change CauchySeq fun n => T n (c • x)
      simp only [map_smul]
      exact (uniformContinuous_const_smul c).comp_cauchySeq hx }
  have h1 : Submodule.span ℂ (Set.range eb) ≤ M := Submodule.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact h j)
  have h2 : x ∈ closure (Submodule.span ℂ (Set.range eb) : Set ell2) := by
    rw [← Submodule.topologicalClosure_coe, eb.dense_span]
    trivial
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  have hδ : 0 < ε / (3 * (R + 1)) := by positivity
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 h2 _ hδ
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (h1 hy : CauchySeq fun n => T n y) (ε / 3) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h3 : ∀ n, dist (T n x) (T n y) < ε / 3 := fun n => by
    rw [dist_eq_norm, ← map_sub]
    refine ((T n).le_of_opNorm_le (hT n) _).trans_lt ?_
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hxy
    have h4 : R * ‖x - y‖ ≤ (R + 1) * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  have h4 := dist_triangle4 (T n x) (T n y) (T N y) (T N x)
  rw [dist_comm (T N y)] at h4
  linarith [h3 n, h3 N, hN n hn]

/-- The columns of the operators with norm at most `R`. -/
def Col (R : ℝ) : Set (ℕ → ell2) := {u | ∃ T : ell2 →L[ℂ] ell2, ‖T‖ ≤ R ∧ ∀ j, T (eb j) = u j}

theorem ext_basis {T T' : ell2 →L[ℂ] ell2} (h : ∀ j, T (eb j) = T' (eb j)) : T = T' :=
  ContinuousLinearMap.ext_on (s := Set.range eb) (by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact eb.dense_span) (by
    rintro _ ⟨j, rfl⟩
    exact h j)

/-- **The columns form a closed set.** -/
theorem isClosed_col (R : ℝ) : IsClosed (Col R) := by
  refine IsSeqClosed.isClosed fun u u₀ hu hlim => ?_
  choose T hT hTu using hu
  have h1 : ∀ j, Tendsto (fun n => T n (eb j)) atTop (𝓝 (u₀ j)) := fun j =>
    ((tendsto_pi_nhds.1 hlim) j).congr fun n => (hTu n j).symm
  choose g hg using fun x => cauchySeq_tendsto_of_complete (cauchy_of_basis hT (fun j => (h1 j).cauchySeq) x)
  refine ⟨continuousLinearMapOfTendsto T (f := g) (tendsto_pi_nhds.2 hg), ?_, fun j =>
    tendsto_nhds_unique (hg _) (h1 j)⟩
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hT 0)) fun x => ?_
  exact le_of_tendsto (hg x).norm (Eventually.of_forall fun n => (T n).le_of_opNorm_le (hT n) x)

/-- The operator with the given columns. -/
noncomputable def op {R : ℝ} (u : Col R) : ell2 →L[ℂ] ell2 := u.2.choose

theorem norm_op_le {R : ℝ} (u : Col R) : ‖op u‖ ≤ R := u.2.choose_spec.1

theorem op_eb {R : ℝ} (u : Col R) (j : ℕ) : op u (eb j) = u.1 j := u.2.choose_spec.2 j

/-- **Continuity.** -/
theorem continuous_op {R : ℝ} {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y] {c : Y → Col R} {g : Y → ell2}
    (hc : Continuous c) (hg : Continuous g) : Continuous fun y => op (c y) (g y) := by
  refine continuous_iff_seqContinuous.2 fun y y₀ hy => ?_
  have h1 : ∀ x, Tendsto (fun n => op (c (y n)) x) atTop (𝓝 (op (c y₀) x)) := by
    have h2 : ∀ j, Tendsto (fun n => op (c (y n)) (eb j)) atTop (𝓝 (op (c y₀) (eb j))) := fun j => by
      simp only [op_eb]
      exact (((continuous_apply j).comp (continuous_subtype_val.comp hc)).tendsto y₀).comp hy
    choose T hT using fun x => cauchySeq_tendsto_of_complete
      (cauchy_of_basis (T := fun n => op (c (y n))) (fun n => norm_op_le _) (fun j => (h2 j).cauchySeq) x)
    have h3 : continuousLinearMapOfTendsto (fun n => op (c (y n))) (f := T) (tendsto_pi_nhds.2 hT) = op (c y₀) :=
      ext_basis fun j => tendsto_nhds_unique (hT _) (h2 j)
    exact fun x => (DFunLike.congr_fun h3 x : T x = _) ▸ hT x
  have h2 : Tendsto (fun n => g (y n)) atTop (𝓝 (g y₀)) := (hg.tendsto y₀).comp hy
  have h3 : Tendsto (fun n => op (c (y n)) (g (y n) - g y₀)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => R * ‖g (y n) - g y₀‖) atTop (𝓝 0) := by
      have h5 := (tendsto_iff_norm_sub_tendsto_zero.1 h2).const_mul R
      rwa [mul_zero] at h5
    exact squeeze_zero_norm (fun n => (op (c (y n))).le_of_opNorm_le (norm_op_le _) _) h4
  have h4 := h3.add (h1 (g y₀))
  rw [zero_add] at h4
  refine h4.congr fun n => ?_
  change op (c (y n)) (g (y n) - g y₀) + op (c (y n)) (g y₀) = op (c (y n)) (g (y n))
  rw [map_sub, sub_add_cancel]

theorem continuous_op_pow {R : ℝ} {Y : Type} [TopologicalSpace Y] [FirstCountableTopology Y] {c : Y → Col R}
    {g : Y → ell2} (hc : Continuous c) (hg : Continuous g) (k : ℕ) : Continuous fun y => (op (c y) ^ k) (g y) := by
  induction k with
  | zero => exact hg
  | succ k ih =>
    refine (continuous_op hc ih).congr fun y => ?_
    rw [pow_succ']
    rfl

/-! ### The upper bound -/

/-- The space of the triples. -/
abbrev Trp (R : ℝ) : Type := Col R × ell2 × ell2

theorem polish_ell2 : PolishSpace ell2 := by
  have := FinInv.ContLat.separableSpace_ell2
  infer_instance

theorem image_aux {Y Z : Type} [TopologicalSpace Y] (t : TopologicalSpace Z) {s : Set Y} (hs : AnalyticSet s)
    {f : Y → Z} (hf : Continuous f) : AnalyticSet (f '' s) := hs.image_of_continuous hf

theorem union_aux {Z : Type} (t : TopologicalSpace Z) {s : ℕ → Set Z} (hs : ∀ n, AnalyticSet (s n)) :
    AnalyticSet (⋃ n, s n) := AnalyticSet.iUnion hs

/-- **The image** of a Borel set of triples. -/
theorem analytic_image {R : ℝ} {s : Set (Trp R)} (hs : @MeasurableSet _ (borel (Trp R)) s) :
    @AnalyticSet _ sot ((fun y : Trp R => op y.1) '' s) := by
  have _ := polish_ell2
  have _ : PolishSpace (Col R) := (isClosed_col R).polishSpace
  let _ : MeasurableSpace (Trp R) := borel (Trp R)
  have _ : BorelSpace (Trp R) := ⟨rfl⟩
  have h1 : AnalyticSet s := MeasurableSet.analyticSet hs
  have h2 : @Continuous _ _ _ sot fun y : Trp R => op y.1 :=
    continuous_induced_rng.2 (continuous_pi fun x => continuous_op continuous_fst continuous_const)
  exact image_aux sot h1 h2

/-- The triples for an invariant subspace. -/
def Inv3 (R : ℝ) : Set (Trp R) :=
  {y | y.2.1 ≠ 0 ∧ y.2.2 ≠ 0 ∧ ∀ k : ℕ, inner ℂ y.2.2 ((op y.1 ^ k) y.2.1) = (0 : ℂ)}

/-- The triples for a quasinilpotent operator. -/
def Qn3 (R : ℝ) : Set (Trp R) := {y | ∀ m : ℕ, ∃ k : ℕ, ‖op y.1 ^ (k + 1)‖ ≤ (1 / ((m : ℝ) + 1)) ^ (k + 1)}

theorem measurable_inv3 (R : ℝ) : @MeasurableSet _ (borel (Trp R)) (Inv3 R) := by
  let _ : MeasurableSpace (Trp R) := borel (Trp R)
  have _ : BorelSpace (Trp R) := ⟨rfl⟩
  have h1 : IsOpen {y : Trp R | y.2.1 ≠ 0} := isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const
  have h2 : IsOpen {y : Trp R | y.2.2 ≠ 0} := isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const
  have h3 : IsClosed {y : Trp R | ∀ k : ℕ, inner ℂ y.2.2 ((op y.1 ^ k) y.2.1) = (0 : ℂ)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_eq ((continuous_snd.comp continuous_snd).inner
      (continuous_op_pow continuous_fst (continuous_fst.comp continuous_snd) k)) continuous_const
  exact h1.measurableSet.inter (h2.measurableSet.inter h3.measurableSet)

theorem measurable_qn3 (R : ℝ) : @MeasurableSet _ (borel (Trp R)) (Qn3 R) := by
  let _ : MeasurableSpace (Trp R) := borel (Trp R)
  have _ : BorelSpace (Trp R) := ⟨rfl⟩
  have h1 : ∀ (k : ℕ) (r : ℝ), 0 ≤ r → IsClosed {y : Trp R | ‖op y.1 ^ k‖ ≤ r} := fun k r hr => by
    have h2 : {y : Trp R | ‖op y.1 ^ k‖ ≤ r} = ⋂ x : ell2, {y : Trp R | ‖(op y.1 ^ k) x‖ ≤ r * ‖x‖} := by
      ext y
      rw [Set.mem_iInter]
      exact ⟨fun h x => (op y.1 ^ k).le_of_opNorm_le h x, fun h => ContinuousLinearMap.opNorm_le_bound _ hr h⟩
    rw [h2]
    exact isClosed_iInter fun x => isClosed_le (continuous_op_pow continuous_fst continuous_const k).norm
      continuous_const
  have h2 : Qn3 R = ⋂ m : ℕ, ⋃ k : ℕ, {y : Trp R | ‖op y.1 ^ (k + 1)‖ ≤ (1 / ((m : ℝ) + 1)) ^ (k + 1)} := by
    ext y
    rw [Set.mem_iInter]
    refine forall_congr' fun m => ?_
    rw [Set.mem_iUnion]
    rfl
  rw [h2]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k => (h1 _ _ (by positivity)).measurableSet

theorem image_inv3 (R : ℝ) (N : Set (ell2 →L[ℂ] ell2)) :
    (fun y : Trp R => op y.1) '' (Inv3 R ∩ {y | op y.1 ∈ N}) = HasInv ∩ N ∩ {T | ‖T‖ ≤ R} := by
  ext T
  constructor
  · rintro ⟨y, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩
    exact ⟨⟨(hasInv_iff _).2 ⟨_, _, h1, h2, h3⟩, h4⟩, norm_op_le _⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨v, w, h4, h5, h6⟩ := (hasInv_iff T).1 h1
    let c : Col R := ⟨fun j => T (eb j), T, h3, fun _ => rfl⟩
    have h7 : op c = T := ext_basis fun j => op_eb c j
    refine ⟨(c, v, w), ⟨⟨h4, h5, fun k => ?_⟩, ?_⟩, h7⟩
    · change inner ℂ w ((op c ^ k) v) = (0 : ℂ)
      rw [h7]
      exact h6 k
    · change op c ∈ N
      rw [h7]
      exact h2

/-- **The upper bound.** -/
theorem upper : stmt_upper := by
  have h1 : ∀ R : ℝ, @AnalyticSet _ sot (HasInv ∩ {T | ‖T‖ ≤ R}) := fun R => by
    have h2 := analytic_image (measurable_inv3 R)
    have h3 := image_inv3 R Set.univ
    rw [show {y : Trp R | op y.1 ∈ Set.univ} = Set.univ from rfl, Set.inter_univ, Set.inter_univ] at h3
    rwa [h3] at h2
  have h2 : ∀ R : ℝ, @AnalyticSet _ sot (HasInv ∩ QN ∩ {T | ‖T‖ ≤ R}) := fun R => by
    have h3 := analytic_image (@MeasurableSet.inter _ (borel (Trp R)) _ _ (measurable_inv3 R) (measurable_qn3 R))
    have h4 := image_inv3 R QN
    rw [show {y : Trp R | op y.1 ∈ QN} = Qn3 R from Set.ext fun y => qn_iff _] at h4
    rwa [h4] at h3
  have h3 : ∀ N : Set (ell2 →L[ℂ] ell2), N = ⋃ n : ℕ, N ∩ {T | ‖T‖ ≤ (n : ℝ)} := fun N => by
    ext T
    rw [Set.mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨n, h⟩ => h.1⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖T‖
    exact ⟨n, h, hn⟩
  refine ⟨?_, ?_, fun R => ⟨h1 R, h2 R⟩⟩
  · rw [h3 HasInv]
    exact union_aux sot fun n => h1 n
  · rw [h3 (HasInv ∩ QN)]
    exact union_aux sot fun n => h2 n

end FinInv.Tree
