import FinInv.SpecTreeB
import FinInv.TreeMain
import FinInv.TreeUpper
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Corollary B

`corB_a : stmt_corB_a`, `corB_b : stmt_corB_b` and `corB_c : stmt_corB_c` of `FinInv/SpecTreeB.lean`. This belongs to
T. S. Tomar, "Operators with invariant subspaces do not form a Borel set". In all three parts the assertion is
transferred to the Cantor space `ℕ → Bool` by the map `fT` of `FinInv/TreeMap.lean`. It is continuous for the operator
norm, its values are quasinilpotent contractions, and `fT S ∈ HasInv` if and only if `S` contains an infinite branch
(`mem_hasInv`).

* `not_analytic`: the set of all `S` without an infinite branch is not analytic, by the diagonal argument of
  `FinInv/TreeDesc.lean`.
* `corB_b`: otherwise this set is the intersection of the inverse images of the complements of the sets `𝒩_k`, and these
  inverse images are analytic.
* `hasInv_of_similar`: if `T` and `S` are similar and `T ∈ HasInv`, then `S ∈ HasInv`. `analytic_sim`: for a set `X` of
  operators whose intersection with the ball of radius `R` is analytic, the set of all `S` for which `fT S` is similar
  to an element of this intersection, by means of operators `V, V⁻¹` with norm at most `R`, is analytic. It is the
  projection of a closed set in a Polish space. `corB_c`: otherwise the set of all `S` without an infinite branch is the
  union of these sets.
* `corB_a`: let `f` be such a map, and let `e_j` be the standard basis. The maps `S ↦ f(fT S) e_j` are defined for the
  sets `S` with an infinite branch and are measurable. Each of them is the restriction of a Borel map `q_j` on the
  whole Cantor space (`Measurable.exists_eq_measurable_comp`). Then `S` contains an infinite branch if and only if
  there are `i, j` with `q_j(S) ≠ 0`, `q_i(S) ≠ e_i` and `⟨e_i - q_i(S), (fT S)^k q_j(S)⟩ = 0` for all `k`. This is a
  Borel set, a contradiction.

The paper extends the map in (a) by a theorem of Kuratowski, for the space of operators.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Tree.CorB

open ISP FinInv.CompLat MeasureTheory Filter Topology Classical

theorem polish_bool : PolishSpace Bool := {
  toSecondCountableTopology := inferInstance
  toIsCompletelyMetrizableSpace := inferInstance }

theorem polish_nat : PolishSpace ℕ := {
  toSecondCountableTopology := inferInstance
  toIsCompletelyMetrizableSpace := inferInstance }

/-- **The sets without an infinite branch** do not form an analytic set. -/
theorem not_analytic : ¬ AnalyticSet {S : ℕ → Bool | ¬ Branch S} := by
  intro h
  have _ := polish_bool
  have hc : Continuous fun y : ℕ → Bool => red y y := continuous_red.comp (continuous_id.prodMk continuous_id)
  have h1 : AnalyticSet {y : ℕ → Bool | ¬ Branch (red y y)} := h.preimage hc
  obtain ⟨s, hs⟩ := exists_code h1
  have h2 := hs s
  rw [← branch_red] at h2
  exact iff_not_self h2.symm

/-! ### The strong operator topology -/

theorem t2_aux {X Y : Type} (t : TopologicalSpace X) [TopologicalSpace Y] [T2Space Y] {f : X → Y}
    (hf : Function.Injective f) (hc : Continuous f) : T2Space X := T2Space.of_injective_continuous hf hc

theorem t2_sot : @T2Space _ sot :=
  t2_aux sot (f := fun (T : ell2 →L[ℂ] ell2) (x : ell2) => T x)
    (fun _ _ h => ContinuousLinearMap.ext fun x => congrFun h x) continuous_induced_dom

theorem pre_aux {X Y : Type} [TopologicalSpace X] [PolishSpace X] (t : TopologicalSpace Y) (ht : T2Space Y) {s : Set Y}
    (hs : AnalyticSet s) {f : X → Y} (hf : Continuous f) : AnalyticSet (f ⁻¹' s) := hs.preimage hf

theorem range_aux {Z : Type} (t : TopologicalSpace Z) {s : Set Z} (hs : AnalyticSet s) :
    s = ∅ ∨ ∃ φ : (ℕ → ℕ) → Z, Continuous φ ∧ Set.range φ = s := by rwa [AnalyticSet] at hs

theorem meas_aux {X Y : Type} (t : TopologicalSpace X) [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) :
    @Measurable _ _ (borel X) (borel Y) f := hf.borel_measurable

theorem continuous_fT_apply (x : ell2) : Continuous fun S => fT S x :=
  (ContinuousLinearMap.apply ℂ ell2 x).continuous.comp continuous_fT

/-- The vector `(fT S)^k v` depends continuously on `S` and `v`. -/
theorem continuous_fT_pow {Y : Type} [TopologicalSpace Y] {c : Y → ℕ → Bool} {g : Y → ell2} (hc : Continuous c)
    (hg : Continuous g) (k : ℕ) : Continuous fun y => (fT (c y) ^ k) (g y) := by
  have h1 : Continuous fun y => fT (c y) ^ k := (continuous_fT.comp hc).pow k
  exact h1.clm_apply hg

theorem continuous_fT_sot : @Continuous _ _ _ sot fT := continuous_induced_rng.2 (continuous_pi continuous_fT_apply)

/-! ### Part (b) -/

/-- **Corollary B(b).** -/
theorem corB_b : stmt_corB_b := by
  intro N hN
  by_contra hcon
  push Not at hcon
  have _ := polish_bool
  refine not_analytic ?_
  have h1 : {S : ℕ → Bool | ¬ Branch S} = ⋂ k, fT ⁻¹' (N k)ᶜ := by
    ext S
    rw [Set.mem_iInter]
    constructor
    · intro hS k hk
      exact hS ((mem_hasInv S).1 ((hN k).1 hk))
    · intro h hS
      obtain ⟨k, hk⟩ := hcon (fT S) ⟨(mem_hasInv S).2 hS, spectrum_fT S⟩
      exact h k hk
  rw [h1]
  refine AnalyticSet.iInter fun k => ?_
  rcases (hN k).2 with h2 | h2
  · have h3 : fT ⁻¹' (N k)ᶜ = fT ⁻¹' ((N k)ᶜ ∩ {T | ‖T‖ ≤ 1}) :=
      Set.ext fun S => ⟨fun h => ⟨h, norm_fT_le S⟩, fun h => h.1⟩
    rw [h3]
    exact pre_aux sot t2_sot (h2 1) continuous_fT_sot
  · have h3 : @MeasurableSet _ (borel (ℕ → Bool)) (fT ⁻¹' N k) := continuous_fT.borel_measurable h2
    have h4 : MeasurableSet (fT ⁻¹' N k) := by rwa [BorelSpace.measurable_eq (α := ℕ → Bool)]
    exact h4.compl.analyticSet

/-! ### Part (c) -/

/-- **Similar operators.** -/
theorem hasInv_of_similar {T S : ell2 →L[ℂ] ell2} (h : Similar T S) (hT : T ∈ HasInv) : S ∈ HasInv := by
  obtain ⟨V, V', h1, h2, h3⟩ := h
  obtain ⟨M, hM, h4, h5⟩ := hT
  have hV : ∀ y, V (V' y) = y := fun y => DFunLike.congr_fun h1 y
  have hTV : ∀ x, T (V x) = V (S x) := fun x => DFunLike.congr_fun h3 x
  have hmem : ∀ x, x ∈ M.comap V.toLinearMap ↔ V x ∈ M := fun _ => Iff.rfl
  refine ⟨M.comap V.toLinearMap, ⟨hM.1.preimage V.continuous, fun x hx => ?_⟩, fun h => ?_, fun h => ?_⟩
  · refine (hmem _).2 ?_
    rw [← hTV]
    exact hM.2 _ ((hmem x).1 hx)
  · obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff M).1 h4
    have h6 : V' m ∈ M.comap V.toLinearMap := (hmem _).2 (by rw [hV]; exact hm)
    rw [h, Submodule.mem_bot] at h6
    exact hm0 (by rw [← hV m, h6, map_zero])
  · refine h5 ((Submodule.eq_top_iff').2 fun y => ?_)
    have h6 : V' y ∈ M.comap V.toLinearMap := by
      rw [h]
      exact Submodule.mem_top
    have h7 := (hmem _).1 h6
    rwa [hV] at h7

/-- The operator with the columns of `V`. -/
theorem exists_col {R : ℝ} {V : ell2 →L[ℂ] ell2} (hV : ‖V‖ ≤ R) : ∃ u : Col R, op u = V :=
  ⟨⟨fun j => V (eb j), V, hV, fun _ => rfl⟩, ext_basis fun j => op_eb _ j⟩

/-- The sets `S` for which `fT S` is similar to an element of `X`, with bounds. -/
def Sim (X : Set (ell2 →L[ℂ] ell2)) (R : ℝ) : Set (ℕ → Bool) :=
  {S | ∃ T' ∈ X ∩ {T | ‖T‖ ≤ R}, ∃ V V' : ell2 →L[ℂ] ell2, ‖V‖ ≤ R ∧ ‖V'‖ ≤ R ∧ V * V' = 1 ∧ V' * V = 1 ∧
    fT S * V = V * T'}

/-- The space of the points, the parameters of the operators in `X`, and the columns of `V` and `V⁻¹`. -/
abbrev Wit (R : ℝ) : Type := (ℕ → Bool) × (ℕ → ℕ) × Col R × Col R

/-- **These sets are analytic.** -/
theorem analytic_sim {X : Set (ell2 →L[ℂ] ell2)} {R : ℝ} (hX : @AnalyticSet _ sot (X ∩ {T | ‖T‖ ≤ R})) :
    AnalyticSet (Sim X R) := by
  have _ := polish_bool
  have _ := polish_nat
  have _ := polish_ell2
  have _ : PolishSpace (Col R) := (isClosed_col R).polishSpace
  rcases range_aux sot hX with h0 | ⟨φ, hφ, hr⟩
  · have h1 : Sim X R = ∅ := Set.eq_empty_iff_forall_notMem.2 fun S hS => by
      obtain ⟨T', hT', -⟩ := hS
      rw [h0] at hT'
      exact Set.notMem_empty _ hT'
    rw [h1]
    exact analyticSet_empty
  -- a closed set in a Polish space
  have hφx : ∀ x, Continuous fun y => φ y x := fun x => (continuous_pi_iff.1 (continuous_induced_rng.1 hφ)) x
  have c1 : Continuous fun p : Wit R => p.2.2.1 := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have c2 : Continuous fun p : Wit R => p.2.2.2 := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have c3 : Continuous fun p : Wit R => p.2.1 := continuous_fst.comp continuous_snd
  have k1 : ∀ x, Continuous fun p : Wit R => op p.2.2.1 x := fun x =>
    continuous_op (c := fun p : Wit R => p.2.2.1) (g := fun _ => x) c1 continuous_const
  have k2 : ∀ x, Continuous fun p : Wit R => op p.2.2.2 x := fun x =>
    continuous_op (c := fun p : Wit R => p.2.2.2) (g := fun _ => x) c2 continuous_const
  have k3 : ∀ x, IsClosed {p : Wit R | op p.2.2.1 (op p.2.2.2 x) = x} := fun x =>
    isClosed_eq (continuous_op (c := fun p : Wit R => p.2.2.1) (g := fun p => op p.2.2.2 x) c1 (k2 x)) continuous_const
  have k4 : ∀ x, IsClosed {p : Wit R | op p.2.2.2 (op p.2.2.1 x) = x} := fun x =>
    isClosed_eq (continuous_op (c := fun p : Wit R => p.2.2.2) (g := fun p => op p.2.2.1 x) c2 (k1 x)) continuous_const
  have k5 : ∀ x, IsClosed {p : Wit R | fT p.1 (op p.2.2.1 x) = op p.2.2.1 (φ p.2.1 x)} := fun x => by
    have h1 : Continuous fun p : Wit R => fT p.1 (op p.2.2.1 x) :=
      (continuous_fT.comp continuous_fst).clm_apply (k1 x)
    have h2 : Continuous fun p : Wit R => op p.2.2.1 (φ p.2.1 x) :=
      continuous_op (c := fun p : Wit R => p.2.2.1) (g := fun p => φ p.2.1 x) c1 ((hφx x).comp c3)
    exact isClosed_eq h1 h2
  have hC := isClosed_iInter fun x => (k3 x).inter ((k4 x).inter (k5 x))
  have h1 := hC.analyticSet.image_of_continuous (continuous_fst : Continuous fun p : Wit R => p.1)
  convert h1 using 1
  ext S
  constructor
  · rintro ⟨T', hT', V, V', hV, hV', h2, h3, h4⟩
    rw [← hr] at hT'
    obtain ⟨y, rfl⟩ := hT'
    obtain ⟨u, rfl⟩ := exists_col hV
    obtain ⟨u', rfl⟩ := exists_col hV'
    refine ⟨(S, y, u, u'), Set.mem_iInter.2 fun x => ⟨?_, ?_, ?_⟩, rfl⟩
    exacts [DFunLike.congr_fun h2 x, DFunLike.congr_fun h3 x, DFunLike.congr_fun h4 x]
  · rintro ⟨⟨S', y, u, u'⟩, hp, rfl⟩
    have h2 := fun x => Set.mem_iInter.1 hp x
    refine ⟨φ y, hr.subset ⟨y, rfl⟩, op u, op u', norm_op_le u, norm_op_le u', ?_, ?_, ?_⟩
    exacts [ContinuousLinearMap.ext fun x => (h2 x).1, ContinuousLinearMap.ext fun x => (h2 x).2.1,
      ContinuousLinearMap.ext fun x => (h2 x).2.2]

/-- **Corollary B(c).** -/
theorem corB_c : stmt_corB_c := by
  intro X hX hXt
  by_contra hcon
  push Not at hcon
  refine not_analytic ?_
  have h1 : {S : ℕ → Bool | ¬ Branch S} = ⋃ n : ℕ, Sim X n := by
    ext S
    rw [Set.mem_iUnion]
    constructor
    · intro hS
      obtain ⟨T', hT', V, V', h2, h3, h4⟩ := hcon (fT S) (spectrum_fT S) fun h => hS ((mem_hasInv S).1 h)
      obtain ⟨n, hn⟩ := exists_nat_ge (‖T'‖ + ‖V‖ + ‖V'‖)
      have e1 := norm_nonneg T'
      have e2 := norm_nonneg V
      have e3 := norm_nonneg V'
      have b1 : ‖T'‖ ≤ (n : ℝ) := by linarith
      exact ⟨n, T', ⟨hT', b1⟩, V, V', by linarith, by linarith, h2, h3, h4⟩
    · rintro ⟨n, T', hT', V, V', -, -, h2, h3, h4⟩ hS
      exact hXt T' hT'.1 (hasInv_of_similar ⟨V, V', h2, h3, h4⟩ ((mem_hasInv S).2 hS))
  rw [h1]
  exact AnalyticSet.iUnion fun n => analytic_sim (hX n)

/-! ### Part (a) -/

/-- The vectors of the standard basis detect the invariant subspace. -/
theorem exists_basis {T P : ell2 →L[ℂ] ell2} (hP : IsStarProjection P) {M : Submodule ℂ ell2} (hM : M ∈ Lat T)
    (h0 : M ≠ ⊥) (h1 : M ≠ ⊤) (hMP : ∀ x, x ∈ M ↔ P x = x) :
    ∃ i j, P (eb j) ≠ 0 ∧ P (eb i) ≠ eb i ∧ ∀ k : ℕ, inner ℂ (eb i - P (eb i)) ((T ^ k) (P (eb j))) = (0 : ℂ) := by
  have hPP : ∀ x, P (P x) = P x := fun x => DFunLike.congr_fun hP.isIdempotentElem x
  have hsa : ∀ x y, (inner ℂ (P x) y : ℂ) = inner ℂ x (P y) := fun x y => by
    have h2 : ContinuousLinearMap.adjoint P = P := hP.isSelfAdjoint
    nth_rw 1 [← h2]
    exact ContinuousLinearMap.adjoint_inner_left P y x
  obtain ⟨j, hj⟩ : ∃ j, P (eb j) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h2 : P = 0 := ext_basis fun j => hcon j
    refine h0 ((Submodule.eq_bot_iff M).2 fun x hx => ?_)
    have h3 := (hMP x).1 hx
    rw [h2] at h3
    exact h3.symm
  obtain ⟨i, hi⟩ : ∃ i, P (eb i) ≠ eb i := by
    by_contra hcon
    push Not at hcon
    have h2 : P = 1 := ext_basis fun i => hcon i
    refine h1 ((Submodule.eq_top_iff').2 fun x => (hMP x).2 ?_)
    rw [h2]
    rfl
  refine ⟨i, j, hj, hi, fun k => ?_⟩
  have h2 : (T ^ k) (P (eb j)) ∈ M := by
    induction k with
    | zero => exact (hMP _).2 (hPP _)
    | succ k ih =>
      rw [pow_succ']
      exact hM.2 _ ih
  rw [← (hMP _).1 h2, ← hsa, map_sub, hPP, sub_self, inner_zero_left]

/-- The points that satisfy the conditions for the numbers `i` and `j`. -/
def Cond (q : ℕ → (ℕ → Bool) → ell2) (i j : ℕ) : Set (ℕ → Bool) :=
  {S | q j S ≠ 0 ∧ q i S ≠ eb i ∧ ∀ k : ℕ, inner ℂ (eb i - q i S) ((fT S ^ k) (q j S)) = (0 : ℂ)}

theorem continuous_form (i k : ℕ) :
    Continuous fun p : (ℕ → Bool) × ell2 × ell2 => (inner ℂ (eb i - p.2.2) ((fT p.1 ^ k) p.2.1) : ℂ) := by
  have h1 : Continuous fun p : (ℕ → Bool) × ell2 × ell2 => (fT p.1 ^ k) p.2.1 :=
    continuous_fT_pow continuous_fst (continuous_fst.comp continuous_snd) k
  exact (continuous_const.sub (continuous_snd.comp continuous_snd)).inner h1

/-- **Measurability.** -/
theorem measurable_cond {q : ℕ → (ℕ → Bool) → ell2}
    (hq : ∀ j, @Measurable _ _ (borel (ℕ → Bool)) (borel ell2) (q j)) (i j : ℕ) :
    @MeasurableSet _ (borel (ℕ → Bool)) (Cond q i j) := by
  have _ := polish_ell2
  let _ : MeasurableSpace (ℕ → Bool) := borel (ℕ → Bool)
  have _ : BorelSpace (ℕ → Bool) := ⟨rfl⟩
  let _ : MeasurableSpace ell2 := borel ell2
  have _ : BorelSpace ell2 := ⟨rfl⟩
  have h1 : MeasurableSet {S | q j S ≠ 0} := hq j (measurableSet_singleton (0 : ell2)).compl
  have h2 : MeasurableSet {S | q i S ≠ eb i} := hq i (measurableSet_singleton (eb i)).compl
  have h3 : ∀ k : ℕ, MeasurableSet {S | (inner ℂ (eb i - q i S) ((fT S ^ k) (q j S)) : ℂ) = 0} := fun k => by
    have h4 : Measurable fun S => ((S, q j S, q i S) : (ℕ → Bool) × ell2 × ell2) :=
      measurable_id.prodMk ((hq j).prodMk (hq i))
    exact ((continuous_form i k).measurable.comp h4) (measurableSet_singleton (0 : ℂ))
  have h5 : Cond q i j = {S | q j S ≠ 0} ∩ ({S | q i S ≠ eb i} ∩
      ⋂ k : ℕ, {S | (inner ℂ (eb i - q i S) ((fT S ^ k) (q j S)) : ℂ) = 0}) := by
    ext S
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    rw [Set.mem_iInter]
    rfl
  rw [h5]
  exact h1.inter (h2.inter (MeasurableSet.iInter h3))

/-- The operator `fT S` for a set `S` with an infinite branch, as an element of `HasInv`. -/
noncomputable def toInv (S : ↥{S : ℕ → Bool | Branch S}) : ↥HasInv := ⟨fT S, (mem_hasInv S).2 S.2⟩

/-- **Extension to the Cantor space.** -/
theorem exists_ext {f : ↥HasInv → (ell2 →L[ℂ] ell2)}
    (hf : @Measurable _ _ (MeasurableSpace.comap Subtype.val (borel (ell2 →L[ℂ] ell2))) (@borel _ sot) f) (j : ℕ) :
    ∃ q : (ℕ → Bool) → ell2, @Measurable _ _ (borel (ℕ → Bool)) (borel ell2) q ∧ ∀ S, f (toInv S) (eb j) = q S := by
  have h1 : @Measurable _ _ (MeasurableSpace.comap Subtype.val (borel (ℕ → Bool)))
      (MeasurableSpace.comap Subtype.val (borel (ell2 →L[ℂ] ell2))) toInv := by
    have h0 := continuous_fT.borel_measurable.comp
      (@comap_measurable ↥{S : ℕ → Bool | Branch S} (ℕ → Bool) (borel (ℕ → Bool)) Subtype.val)
    exact measurable_comap_iff.2 h0
  have h2 : @Continuous _ _ sot _ fun T : ell2 →L[ℂ] ell2 => T (eb j) :=
    @Continuous.comp _ _ _ sot _ _ _ _ (continuous_apply (eb j)) continuous_induced_dom
  have h3 := (meas_aux sot h2).comp (hf.comp h1)
  have _ := polish_ell2
  let _ : MeasurableSpace ell2 := borel ell2
  have _ : BorelSpace ell2 := ⟨rfl⟩
  let _ : MeasurableSpace (ℕ → Bool) := borel (ℕ → Bool)
  obtain ⟨q, hq, h4⟩ := h3.exists_eq_measurable_comp
  exact ⟨q, hq, fun S => congrFun h4 S⟩

/-- **Corollary B(a)** for the norm topology. -/
theorem no_choice {f : ↥HasInv → (ell2 →L[ℂ] ell2)}
    (hf : @Measurable _ _ (MeasurableSpace.comap Subtype.val (borel (ell2 →L[ℂ] ell2))) (@borel _ sot) f)
    (hsel : Selects f) : False := by
  choose q hq hqf using exists_ext hf
  refine branch_not_borel ?_
  have h1 : {S : ℕ → Bool | Branch S} = ⋃ i, ⋃ j, Cond q i j := by
    ext S
    simp only [Set.mem_iUnion]
    constructor
    · intro hS
      obtain ⟨hP, M, hM, h2, h3, h4⟩ := hsel (toInv ⟨S, hS⟩)
      obtain ⟨i, j, h5, h6, h7⟩ := exists_basis hP hM h2 h3 h4
      have h8 : ∀ j, f (toInv ⟨S, hS⟩) (eb j) = q j S := fun j => hqf j ⟨S, hS⟩
      rw [h8] at h5 h6
      refine ⟨i, j, h5, h6, fun k => ?_⟩
      have h9 := h7 k
      rw [h8, h8] at h9
      exact h9
    · rintro ⟨i, j, h2, h3, h4⟩
      exact (mem_hasInv S).1 ((hasInv_iff (fT S)).2 ⟨q j S, eb i - q i S, h2, sub_ne_zero.2 (Ne.symm h3), h4⟩)
  rw [h1]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => measurable_cond hq i j

/-- **Corollary B(a).** -/
theorem corB_a : stmt_corB_a := by
  rintro t ht ⟨f, hf, hsel⟩
  exact no_choice (@Measurable.mono _ _ _ _ _ _ _ hf (MeasurableSpace.comap_mono (borel_anti ht)) le_rfl) hsel

end FinInv.Tree.CorB
