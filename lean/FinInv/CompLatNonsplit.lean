import FinInv.SpecCompLatHull
import FinInv.SpecCompLatForce
import FinInv.CompLatStep

/-!
# Nonsplitting sets and the finite lattices

This is Subsection 2.3 of T. S. Tomar, "Compact lattices of invariant subspaces", version 3, for families of subsets
with the property `LowerHemi`, and the choice of the labels in the proof of Proposition 3.4. For the credits see
`FinInv/SpecCompLatHull.lean`.

* `Flat χ`, `exists_flat`: the functions `χ_i` can be chosen such that every `χ_i` is constant near `0` and near `1`,
  (2.2).
* `exists_witness`: **Lemma 2.3**. Let `C₀` and `C₁` be compact subsets of `X` with `0 ∉ C₀` and `1 ∉ C₁`. There is
  `ε > 0` such that for all `l ∈ Λ`, `p ∈ C₀` and `q ∈ C₁` there is `z ∈ S(l)` for which neither `p ⪯_ε z` nor
  `z ⪯_ε q`. For the proof take limits `l`, `p`, `q` for `ε → 0`. There is `z ∈ S(l)` with `p ≰ z` and `z ≰ q`, and
  all points near `z` have this property with a fixed `ε` for all `p'`, `q'` near `p`, `q`.
* `ZZ ε`: the compact set `Z(ε)`, which contains the points `z` of Lemma 2.3 and does not contain `0` and `1`.
* `CBel η C i`, `CAbo η C j`: the label `i` is controlled from below by `C`, and `j` from above.
* `exists_seq`: sets `C₀(0) ⊆ … ⊆ C₀(4)` and `C₁(0) ⊆ … ⊆ C₁(4)` and numbers `ε_0, …, ε_3`, chosen one after the other.
  In `exists_forcing` they depend only on `X`, the functions `χ_i`, `k` and the family, not on `N` or on the step.
* `famT S`: for `l ∈ Λ` the set of the pairs `(z⁻, z⁺)`, `z ∈ S(l)`.
* `exists_forcing`: **Lemma 2.4** and the hypothesis `Forcing` of `stmt_next3`, for all steps with a sufficiently
  small `η`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Filter Topology

universe u v

/-! ### Functions that are constant near `0` and near `1` -/

section Flat

variable {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] {χ : ℕ → X → ℝ}

/-- Every `χ_i` is constant near `0` and near `1`. -/
def Flat (χ : ℕ → X → ℝ) : Prop := ∀ i, (∀ᶠ z in 𝓝 (⊥ : X), χ i z = 0) ∧ ∀ᶠ z in 𝓝 (⊤ : X), χ i z = 1

theorem chi_nonneg (hχ : IsDetermining χ) (i : ℕ) (z : X) : 0 ≤ χ i z := by
  rw [← hχ.bot i]
  exact hχ.mono i bot_le

theorem chi_le_one (hχ : IsDetermining χ) (i : ℕ) (z : X) : χ i z ≤ 1 := by
  rw [← hχ.top i]
  exact hχ.mono i le_top

/-- The function that is `0` on `[0, 1/m]`, `1` on `[1 - 1/m, 1]` and affine in between. -/
noncomputable def gfl (m : ℝ) (x : ℝ) : ℝ := max 0 (min 1 ((x - 1 / m) / (1 - 2 / m)))

theorem gfl_den {m : ℝ} (hm : 3 ≤ m) : 0 < 1 - 2 / m := by
  have h1 : 2 / m < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  linarith

theorem gfl_zero {m x : ℝ} (hm : 3 ≤ m) (hx : x ≤ 1 / m) : gfl m x = 0 := by
  have h1 : (x - 1 / m) / (1 - 2 / m) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (gfl_den hm).le
  exact max_eq_left ((min_le_right _ _).trans h1)

theorem gfl_one {m x : ℝ} (hm : 3 ≤ m) (hx : 1 - 1 / m ≤ x) : gfl m x = 1 := by
  have h1 : 1 ≤ (x - 1 / m) / (1 - 2 / m) := by
    rw [le_div_iff₀ (gfl_den hm)]
    have h2 : 2 / m = 1 / m + 1 / m := by ring
    linarith
  rw [gfl, min_eq_left h1]
  exact max_eq_right zero_le_one

theorem gfl_mono {m : ℝ} (hm : 3 ≤ m) : Monotone (gfl m) := fun x y hxy =>
  max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith) (gfl_den hm).le))

theorem gfl_lt {m x y : ℝ} (hm : 3 ≤ m) (hxy : y < x) (hx : 1 / m < x) (hy : y < 1 - 1 / m) : gfl m y < gfl m x := by
  have hd := gfl_den hm
  have h1 : (y - 1 / m) / (1 - 2 / m) < (x - 1 / m) / (1 - 2 / m) := div_lt_div_of_pos_right (by linarith) hd
  have h2 : 0 < (x - 1 / m) / (1 - 2 / m) := div_pos (by linarith) hd
  have h3 : (y - 1 / m) / (1 - 2 / m) < 1 := by
    rw [div_lt_one hd]
    have h2 : 2 / m = 1 / m + 1 / m := by ring
    linarith
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  exact max_lt (lt_min one_pos h2) (lt_min ((min_le_right _ _).trans_lt h3) ((min_le_right _ _).trans_lt h1))

/-- **(2.2).** -/
theorem exists_flat (hχ : IsDetermining χ) : ∃ χ' : ℕ → X → ℝ, IsDetermining χ' ∧ Flat χ' := by
  have hm : ∀ n : ℕ, (3 : ℝ) ≤ (n : ℝ) + 3 := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hinv : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 3) := fun n => by positivity
  have hgc : ∀ m : ℝ, Continuous (gfl m) := fun m =>
    continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))
  refine ⟨fun n z => gfl ((n.unpair.2 : ℝ) + 3) (χ n.unpair.1 z), ⟨fun n => (hgc _).comp (hχ.cont _), fun n x y hxy =>
    gfl_mono (hm _) (hχ.mono _ hxy), fun n => ?_, fun n => ?_, fun a b hab => ?_⟩, fun n => ⟨?_, ?_⟩⟩
  · exact gfl_zero (hm _) (by rw [hχ.bot]; exact (hinv _).le)
  · exact gfl_one (hm _) (by rw [hχ.top]; linarith [hinv n.unpair.2])
  · refine hχ.le a b fun i => ?_
    by_contra hlt
    push Not at hlt
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (hinv n).le) (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 := chi_nonneg hχ i b
    have h3 := chi_le_one hχ i a
    obtain ⟨n, h4, h5⟩ := ((h1.eventually_lt_const (show 0 < χ i a by linarith)).and
      (h1.eventually_lt_const (show 0 < 1 - χ i b by linarith))).exists
    have h6 := hab (Nat.pair i n)
    simp only [Nat.unpair_pair] at h6
    exact not_lt_of_ge h6 (gfl_lt (hm n) hlt h4 (by linarith))
  · have h1 := (hχ.cont n.unpair.1).tendsto ⊥
    rw [hχ.bot] at h1
    filter_upwards [h1.eventually_lt_const (hinv n.unpair.2)] with z hz
    exact gfl_zero (hm _) hz.le
  · have h1 := (hχ.cont n.unpair.1).tendsto ⊤
    rw [hχ.top] at h1
    filter_upwards [h1.eventually_const_lt (show 1 - 1 / ((n.unpair.2 : ℝ) + 3) < 1 by linarith [hinv n.unpair.2])]
      with z hz
    exact gfl_one (hm _) hz.le

end Flat

/-! ### Lemma 2.3 -/

section Witness

variable {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] [CompactSpace X] {χ : ℕ → X → ℝ} {Λ : Type v}
  [TopologicalSpace Λ] [CompactSpace Λ] {S : Λ → Set X}

theorem not_below_iff {ε : ℝ} {a b : X} : ¬ Below χ ε a b ↔ ∃ i : ℕ, ((i : ℝ) + 1) * ε ≤ 1 ∧ χ i b + ε < χ i a := by
  unfold Below
  push Not
  rfl

/-- **Lemma 2.3.** -/
theorem exists_witness (hχ : IsDetermining χ) (hS : LowerHemi S) (hns : ∀ l, ¬ SplittingSet (S l)) {C₀ C₁ : Set X}
    (hC₀ : IsClosed C₀) (hC₁ : IsClosed C₁) (h0 : ⊥ ∉ C₀) (h1 : ⊤ ∉ C₁) : ∃ ε : ℝ, 0 < ε ∧ ∀ l, ∀ p ∈ C₀, ∀ q ∈ C₁,
      ∃ z ∈ S l, ¬ Below χ ε p z ∧ ¬ Below χ ε z q := by
  by_contra hcon
  push Not at hcon
  choose l p hp q hq hz using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  -- the limits
  obtain ⟨l₀, -, hl⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map l) (by simp)
  obtain ⟨p₀, hp₀, hp'⟩ := hC₀.isCompact.ultrafilter_le_nhds ((hyperfilter ℕ).map p) (by
    simp only [Ultrafilter.coe_map, le_principal_iff]
    exact Filter.mem_map.2 (Filter.univ_mem' hp))
  obtain ⟨q₀, hq₀, hq'⟩ := hC₁.isCompact.ultrafilter_le_nhds ((hyperfilter ℕ).map q) (by
    simp only [Ultrafilter.coe_map, le_principal_iff]
    exact Filter.mem_map.2 (Filter.univ_mem' hq))
  have tl : Tendsto l (hyperfilter ℕ : Filter ℕ) (𝓝 l₀) := hl
  have tp : Tendsto p (hyperfilter ℕ : Filter ℕ) (𝓝 p₀) := hp'
  have tq : Tendsto q (hyperfilter ℕ : Filter ℕ) (𝓝 q₀) := hq'
  -- a point for the limits
  obtain ⟨z, hzS, hz1, hz2⟩ : ∃ z ∈ S l₀, ¬ p₀ ≤ z ∧ ¬ z ≤ q₀ := by
    by_contra h2
    push Not at h2
    refine hns l₀ ⟨p₀, q₀, fun h3 => h0 ?_, fun h3 => h1 ?_, fun x hx => ?_⟩
    · rwa [isBot_iff_eq_bot.1 h3] at hp₀
    · rwa [isTop_iff_eq_top.1 h3] at hq₀
    · by_cases h4 : p₀ ≤ x
      · exact Or.inl h4
      · exact Or.inr (h2 x hx h4)
  obtain ⟨i, hi⟩ : ∃ i, χ i z < χ i p₀ := by
    by_contra h2
    push Not at h2
    exact hz1 (hχ.le _ _ h2)
  obtain ⟨j, hj⟩ : ∃ j, χ j q₀ < χ j z := by
    by_contra h2
    push Not at h2
    exact hz2 (hχ.le _ _ h2)
  obtain ⟨a, ha1, ha2⟩ := _root_.exists_between hi
  obtain ⟨b, hb1, hb2⟩ := _root_.exists_between hj
  obtain ⟨a', ha3, ha4⟩ := _root_.exists_between ha2
  obtain ⟨b', hb3, hb4⟩ := _root_.exists_between hb1
  -- the points near `z`
  have hU : IsOpen {x : X | χ i x < a ∧ b < χ j x} :=
    (isOpen_lt (hχ.cont i) continuous_const).inter (isOpen_lt continuous_const (hχ.cont j))
  have e1 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (S (l n) ∩ {x : X | χ i x < a ∧ b < χ j x}).Nonempty :=
    tl.eventually ((hS _ hU).mem_nhds ⟨z, hzS, ha1, hb2⟩)
  have e2 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a' < χ i (p n) :=
    (((hχ.cont i).tendsto p₀).comp tp).eventually_const_lt ha4
  have e3 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), χ j (q n) < b' :=
    (((hχ.cont j).tendsto q₀).comp tq).eventually_lt_const hb3
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ : Filter ℕ) (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  have hεi : ∀ i : ℕ, ∀ᶠ n : ℕ in (hyperfilter ℕ : Filter ℕ), ((i : ℝ) + 1) * (1 / ((n : ℝ) + 1)) ≤ 1 := fun i => by
    have h2 := hε.const_mul ((i : ℝ) + 1)
    rw [mul_zero] at h2
    exact h2.eventually_le_const one_pos
  obtain ⟨n, ⟨⟨⟨⟨⟨⟨x, hxS, hx1, hx2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ :=
    ((((((e1.and e2).and e3).and (hεi i)).and (hεi j)).and (hε.eventually_lt_const (sub_pos.2 ha3))).and
      (hε.eventually_lt_const (sub_pos.2 hb4))).exists
  refine not_below_iff.2 ⟨j, h6, ?_⟩ (hz n x hxS (not_below_iff.2 ⟨i, h5, ?_⟩))
  · linarith
  · linarith

/-- The compact set `Z(ε)`. -/
def ZZ (χ : ℕ → X → ℝ) (ε : ℝ) : Set X :=
  {z | (∃ i : ℕ, ((i : ℝ) + 1) * ε ≤ 1 ∧ ε ≤ χ i z) ∧ ∃ i : ℕ, ((i : ℝ) + 1) * ε ≤ 1 ∧ χ i z ≤ 1 - ε}

theorem finite_range {ε : ℝ} (hε : 0 < ε) : {i : ℕ | ((i : ℝ) + 1) * ε ≤ 1}.Finite := by
  refine (Set.finite_Iio (⌈1 / ε⌉₊ + 1)).subset fun i hi => ?_
  have h1 : ((i : ℝ) + 1) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    exact hi
  have h2 := Nat.le_ceil (1 / ε)
  have h3 : (i : ℝ) < (⌈1 / ε⌉₊ + 1 : ℕ) := by
    push_cast
    linarith
  exact_mod_cast h3

theorem isClosed_ZZ (hχ : IsDetermining χ) {ε : ℝ} (hε : 0 < ε) : IsClosed (ZZ χ ε) := by
  have h1 : ZZ χ ε = (⋃ i ∈ {i : ℕ | ((i : ℝ) + 1) * ε ≤ 1}, {z | ε ≤ χ i z}) ∩
      ⋃ i ∈ {i : ℕ | ((i : ℝ) + 1) * ε ≤ 1}, {z | χ i z ≤ 1 - ε} := by
    ext z
    simp only [ZZ, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rw [h1]
  exact ((finite_range hε).isClosed_biUnion fun i _ => isClosed_le continuous_const (hχ.cont i)).inter
    ((finite_range hε).isClosed_biUnion fun i _ => isClosed_le (hχ.cont i) continuous_const)

theorem bot_notMem_ZZ (hχ : IsDetermining χ) {ε : ℝ} (hε : 0 < ε) : ⊥ ∉ ZZ χ ε := fun ⟨⟨i, _, h1⟩, _⟩ => by
  rw [hχ.bot] at h1
  linarith

theorem top_notMem_ZZ (hχ : IsDetermining χ) {ε : ℝ} (hε : 0 < ε) : ⊤ ∉ ZZ χ ε := fun ⟨_, i, _, h1⟩ => by
  rw [hχ.top] at h1
  linarith

/-- The points of Lemma 2.3 belong to `Z(ε)`. -/
theorem mem_ZZ (hχ : IsDetermining χ) {ε : ℝ} {p q z : X} (h1 : ¬ Below χ ε p z) (h2 : ¬ Below χ ε z q) :
    z ∈ ZZ χ ε := by
  obtain ⟨i, hi, h3⟩ := not_below_iff.1 h1
  obtain ⟨j, hj, h4⟩ := not_below_iff.1 h2
  exact ⟨⟨j, hj, by linarith [chi_nonneg hχ j q]⟩, i, hi, by linarith [chi_le_one hχ i p]⟩

/-- **The sets and the numbers**, chosen one after the other. -/
theorem exists_seq (hχ : IsDetermining χ) (hS : LowerHemi S) (hns : ∀ l, ¬ SplittingSet (S l)) {C₀ C₁ : Set X}
    (hC₀ : IsClosed C₀) (hC₁ : IsClosed C₁) (h0 : ⊥ ∉ C₀) (h1 : ⊤ ∉ C₁) : ∃ (D₀ D₁ : ℕ → Set X) (ε : ℕ → ℝ),
      D₀ 0 = C₀ ∧ D₁ 0 = C₁ ∧ (∀ n, 0 < ε n) ∧ (∀ n, D₀ (n + 1) = D₀ n ∪ ZZ χ (ε n)) ∧
        (∀ n, D₁ (n + 1) = D₁ n ∪ ZZ χ (ε n)) ∧ ∀ n l, ∀ p ∈ D₀ n, ∀ q ∈ D₁ n,
          ∃ z ∈ S l, ¬ Below χ (ε n) p z ∧ ¬ Below χ (ε n) z q := by
  let Q := {D : Set X × Set X // IsClosed D.1 ∧ IsClosed D.2 ∧ ⊥ ∉ D.1 ∧ ⊤ ∉ D.2}
  choose f hf1 hf2 using fun D : Q => exists_witness hχ hS hns D.2.1 D.2.2.1 D.2.2.2.1 D.2.2.2.2
  let F : ℕ → Q := fun n => Nat.rec ⟨(C₀, C₁), hC₀, hC₁, h0, h1⟩ (fun _ D => ⟨(D.1.1 ∪ ZZ χ (f D), D.1.2 ∪ ZZ χ (f D)),
    D.2.1.union (isClosed_ZZ hχ (hf1 D)), D.2.2.1.union (isClosed_ZZ hχ (hf1 D)),
    fun h => h.elim D.2.2.2.1 (bot_notMem_ZZ hχ (hf1 D)), fun h => h.elim D.2.2.2.2 (top_notMem_ZZ hχ (hf1 D))⟩) n
  exact ⟨fun n => (F n).1.1, fun n => (F n).1.2, fun n => f (F n), rfl, rfl, fun n => hf1 _, fun _ => rfl, fun _ => rfl,
    fun n l p hp q hq => hf2 (F n) l p hp q hq⟩

end Witness

/-! ### Lemma 2.4 -/

section Control

variable {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] {χ : ℕ → X → ℝ}

/-- The label `i` is controlled from below by `C`. -/
def CBel (χ : ℕ → X → ℝ) (k N : ℕ) (η : ℝ) (C : Set X) (i : FL χ k N) : Prop :=
  ∃ p ∈ C, ∀ z t, i ≤ pt χ k N t z → Below χ η p z

/-- The label `j` is controlled from above by `C`. -/
def CAbo (χ : ℕ → X → ℝ) (k N : ℕ) (η : ℝ) (C : Set X) (j : FL χ k N) : Prop :=
  ∃ q ∈ C, ∀ z t, pt χ k N t z ≤ j → Below χ η z q

/-- The points with `χ_i > 0` for some `i < k`. -/
def Cz (χ : ℕ → X → ℝ) (k : ℕ) : Set X := closure {c | ∃ i < k, 0 < χ i c}

/-- The points with `χ_i < 1` for some `i < k`. -/
def Co (χ : ℕ → X → ℝ) (k : ℕ) : Set X := closure {c | ∃ i < k, χ i c < 1}

theorem bot_notMem_Cz (hf : Flat χ) (k : ℕ) : ⊥ ∉ Cz χ k := fun h => by
  have h1 : ∀ᶠ z in 𝓝 (⊥ : X), ∀ i ∈ Finset.range k, χ i z = 0 := (eventually_all_finset _).2 fun i _ => (hf i).1
  obtain ⟨z, h2, i, hi, h3⟩ := (mem_closure_iff_nhds.1 h) _ h1
  exact h3.ne' (h2 i (Finset.mem_range.2 hi))

theorem top_notMem_Co (hf : Flat χ) (k : ℕ) : ⊤ ∉ Co χ k := fun h => by
  have h1 : ∀ᶠ z in 𝓝 (⊤ : X), ∀ i ∈ Finset.range k, χ i z = 1 := (eventually_all_finset _).2 fun i _ => (hf i).2
  obtain ⟨z, h2, i, hi, h3⟩ := (mem_closure_iff_nhds.1 h) _ h1
  exact h3.ne (h2 i (Finset.mem_range.2 hi))

theorem mem_Cz (hχ : IsDetermining χ) {k N : ℕ} {t : Shift} {c : X} (h : pt χ k N t c ≠ ⊥) : c ∈ Cz χ k := by
  refine subset_closure ?_
  by_contra h1
  have h2 : ∀ i < k, χ i c = 0 := fun i hi => le_antisymm (not_lt.1 fun h3 => h1 ⟨i, hi, h3⟩) (chi_nonneg hχ i c)
  refine h (le_antisymm ?_ bot_le)
  rw [← pt_bot hχ t]
  refine pt_le_pt_iff.2 fun i => ?_
  unfold gridPt
  rw [h2 i i.2, hχ.bot]

theorem mem_Co (hχ : IsDetermining χ) {k N : ℕ} {t : Shift} {c : X} (h : pt χ k N t c ≠ ⊤) : c ∈ Co χ k := by
  refine subset_closure ?_
  by_contra h1
  have h2 : ∀ i < k, χ i c = 1 := fun i hi => le_antisymm (chi_le_one hχ i c) (not_lt.1 fun h3 => h1 ⟨i, hi, h3⟩)
  refine h (le_antisymm le_top ?_)
  rw [← pt_top hχ t]
  refine pt_le_pt_iff.2 fun i => ?_
  unfold gridPt
  rw [h2 i i.2, hχ.top]

/-- The element `z⁺`. -/
noncomputable def zpl (hχ : IsDetermining χ) (k N : ℕ) (z : X) : FL χ k N :=
  pt χ k N (exists_shift_max hχ k N z).choose z

theorem pt_le_zpl (hχ : IsDetermining χ) (k N : ℕ) (z : X) (t : Shift) : pt χ k N t z ≤ zpl hχ k N z :=
  (exists_shift_max hχ k N z).choose_spec t

/-- The family of the sets of the pairs `(z⁻, z⁺)`. -/
noncomputable def famT {Λ : Type v} (hχ : IsDetermining χ) (k N : ℕ) (S : Λ → Set X) :
    Set (Set (FL χ k N × FL χ k N)) :=
  Set.range fun l => {p | ∃ z ∈ S l, p = (pt χ k N zeroShift z, zpl hχ k N z)}

/-- The hypothesis `Forcing` holds for all steps from the level `k` with a number `η ≤ η₀`. -/
def ForceProp {Λ : Type v} (hχ : IsDetermining χ) (k : ℕ) (S : Λ → Set X) (η₀ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ (N k' N' : ℕ) (A : Type) (t : A → Shift) (φ : A → FL χ k' N' →o FL χ k N)
    (c : FL χ k' N' → A → X),
    (∀ L z σ, (L ≤ pt χ k' N' σ z → ∀ α, Below χ η (c L α) z) ∧ (pt χ k' N' σ z ≤ L → ∀ α, Below χ η z (c L α))) →
    (∀ L α, φ α L = ⨅ L₁ : {L₁ // L ≤ L₁}, pt χ k N (t α) (c L₁ α)) →
    (∀ a b σ σ', pt χ k' N' σ a ≤ pt χ k' N' σ' b → Below χ η a b) →
    ∃ I J, Forcing φ I J (famT hχ k' N' S)

/-- **Lemma 2.4 and the labels.** -/
theorem exists_forcing [CompactSpace X] {Λ : Type v} [TopologicalSpace Λ] [CompactSpace Λ] [Nonempty Λ] {S : Λ → Set X}
    (hχ : IsDetermining χ) (hf : Flat χ) (hS : LowerHemi S) (hns : ∀ l, ¬ SplittingSet (S l)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ForceProp hχ k S η₀ := by
  obtain ⟨D₀, D₁, ε, h0, h1, hε, h2, h3, h4⟩ := exists_seq hχ hS hns (isClosed_closure (s := {c | ∃ i < k, 0 < χ i c}))
    (isClosed_closure (s := {c | ∃ i < k, χ i c < 1})) (bot_notMem_Cz hf k) (top_notMem_Co hf k)
  obtain ⟨η₀, hη₀, hη₀'⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ l < 4, η₀ ≤ ε l :=
    ⟨min (min (ε 0) (ε 1)) (min (ε 2) (ε 3)), lt_min (lt_min (hε 0) (hε 1)) (lt_min (hε 2) (hε 3)), fun l hl => by
      interval_cases l
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨η₀, hη₀, fun η hη hηη N k' N' A t φ c p3 p4 p5 => ⟨fun l => {i | CBel χ k' N' η (D₀ l) i},
    fun l => {j | CAbo χ k' N' η (D₁ l) j}, ⟨Set.range_nonempty _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · -- the rows
    rintro i ⟨α, hα⟩
    refine ⟨c i α, ?_, fun z σ hz => (p3 i z σ).1 hz α⟩
    rw [h0]
    refine mem_Cz hχ (N := N) (t := t α) fun h5 => hα (le_antisymm ?_ bot_le)
    rw [p4 i α, ← h5]
    exact iInf_le (fun L₁ : {L₁ // i ≤ L₁} => pt χ k N (t α) (c L₁ α)) ⟨i, le_rfl⟩
  · -- the columns
    rintro j ⟨α, hα⟩
    obtain ⟨L₁, hL₁, h5⟩ : ∃ L₁, j ≤ L₁ ∧ pt χ k N (t α) (c L₁ α) ≠ ⊤ := by
      by_contra h5
      push Not at h5
      refine hα ?_
      rw [p4 j α]
      exact iInf_eq_top.2 fun L₁ => h5 L₁.1 L₁.2
    refine ⟨c L₁ α, ?_, fun z σ hz => (p3 L₁ z σ).2 (hz.trans hL₁) α⟩
    rw [h1]
    exact mem_Co hχ h5
  · refine ⟨⊤, ?_, fun z σ hz => p5 ⊤ z zeroShift σ (by rwa [pt_top hχ])⟩
    rw [h0]
    exact subset_closure ⟨0, hk, by rw [hχ.top]; exact one_pos⟩
  · refine ⟨⊥, ?_, fun z σ hz => p5 z ⊥ σ zeroShift (by rwa [pt_bot hχ])⟩
    rw [h1]
    exact subset_closure ⟨0, hk, by rw [hχ.bot]; exact one_pos⟩
  · rintro l i ⟨p, hp, h5⟩
    exact ⟨p, by rw [h2]; exact Or.inl hp, h5⟩
  · rintro l j ⟨q, hq, h5⟩
    exact ⟨q, by rw [h3]; exact Or.inl hq, h5⟩
  · rintro l hl _ ⟨l', rfl⟩ i ⟨p, hp, h5⟩ j ⟨q, hq, h6⟩
    obtain ⟨z, hzS, h7, h8⟩ := h4 l l' p hp q hq
    have hηl := hηη.trans (hη₀' l hl)
    have h9 := mem_ZZ hχ h7 h8
    refine ⟨(pt χ k' N' zeroShift z, zpl hχ k' N' z), ⟨z, hzS, rfl⟩, fun h10 => h7 ((h5 z _ h10).mono hηl),
      fun h10 => h8 ((h6 z _ h10).mono hηl), ⟨z, ?_, fun w σ hw => p5 z w _ _ hw⟩, z, ?_, fun w σ hw => p5 w z _ _ hw⟩
    · rw [h2]
      exact Or.inr h9
    · rw [h3]
      exact Or.inr h9

end Control

end FinInv.CompLat
