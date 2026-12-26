import FinInv.CompLatOrder

/-!
# The relations `a ⪯_ε b`, interpolation, and scales

`χ_i` are functions that determine the order of a compact ordered lattice `X` (`IsDetermining`), and `Below χ ε a b`
is the relation `a ⪯_ε b`.

* `Below.mono`, `Below.trans`: `⪯_ε` becomes weaker if `ε` increases, and `a ⪯_ε b ⪯_{ε'} c` implies `a ⪯_{ε + ε'} c`.
* `eventually_below`: if `y` is close to `x`, then `y ⪯_ε x` and `x ⪯_ε y`.
* `le_of_tendsto_below`: if `a_j → a`, `b_j → b` and `a_j ⪯_{ε_j} b_j` with `ε_j → 0`, then `a ≤ b`.
* `exists_interp`: **Lemma 2.1**. For `ε' > 0` there is `ε > 0` such that for all sets `A`, `B` with `a ⪯_ε b` for all
  `a ∈ A`, `b ∈ B` there is `c` with `a ⪯_{ε'} c ⪯_{ε'} b` for all `a ∈ A`, `b ∈ B`. If this is false for
  `ε = 1/(n+1)`, `n = 0, 1, …`, with sets `A_n`, `B_n`, let `A` and `B` be the sets of the limits of sequences
  `a_n ∈ A_n` and `b_n ∈ B_n` along an ultrafilter. Then `a ≤ b` for `a ∈ A`, `b ∈ B`, and an element `c` between `A`
  and `B` has the required property for almost all `n`. (The paper uses the Hausdorff metric, for closed sets.)
* `exists_scales`: a finite sequence of numbers `ε_0 < ε_1 < … < ε_{H+1} ≤ δ/2` with `2 ε_r ≤ ε_{r+1}` and the
  property of Lemma 2.1 for `ε = ε_r`, `ε' = ε_{r+1}`.
-/

namespace FinInv.CompLat

open Filter Topology

universe u

variable {X : Type u} {χ : ℕ → X → ℝ}

theorem Below.mono {ε ε' : ℝ} {a b : X} (h : Below χ ε a b) (hε : ε ≤ ε') : Below χ ε' a b := fun i hi => by
  have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h2 := h i ((mul_le_mul_of_nonneg_left hε h1.le).trans hi)
  linarith

theorem Below.trans {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') {a b c : X} (h : Below χ ε a b) (h' : Below χ ε' b c) :
    Below χ (ε + ε') a c := fun i hi => by
  have h1 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have h2 := h i (by nlinarith)
  have h3 := h' i (by nlinarith)
  linarith

/-- The property in Lemma 2.1. -/
def Interp (χ : ℕ → X → ℝ) (ε ε' : ℝ) : Prop :=
  ∀ A B : Set X, (∀ a ∈ A, ∀ b ∈ B, Below χ ε a b) → ∃ c, (∀ a ∈ A, Below χ ε' a c) ∧ ∀ b ∈ B, Below χ ε' c b

theorem Interp.mono {ε ε₁ ε' : ℝ} (h : Interp χ ε ε') (h1 : ε₁ ≤ ε) : Interp χ ε₁ ε' := fun A B hAB =>
  h A B fun a ha b hb => (hAB a ha b hb).mono h1

section Top

variable [TopologicalSpace X]

section Partial

variable [PartialOrder X] [BoundedOrder X] (hχ : IsDetermining χ)
include hχ

theorem below_of_le {ε : ℝ} (hε : 0 ≤ ε) {a b : X} (h : a ≤ b) : Below χ ε a b := fun i _ => by
  have := hχ.mono i h
  linarith

theorem eventually_below {ε : ℝ} (hε : 0 < ε) (x : X) : ∀ᶠ y in 𝓝 x, Below χ ε y x ∧ Below χ ε x y := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have h1 : ∀ i ∈ Finset.range m, ∀ᶠ y in 𝓝 x, |χ i y - χ i x| < ε := fun i _ => by
    have h2 := (hχ.cont i).tendsto x
    filter_upwards [Metric.tendsto_nhds.1 h2 ε hε] with y hy
    rwa [Real.dist_eq] at hy
  filter_upwards [(Filter.eventually_all_finset _).2 h1] with y hy
  have h3 : ∀ i : ℕ, ((i : ℝ) + 1) * ε ≤ 1 → |χ i y - χ i x| < ε := fun i hi => by
    refine hy i (Finset.mem_range.2 ?_)
    have h4 : (i : ℝ) + 1 ≤ 1 / ε := (le_div_iff₀ hε).2 hi
    have h5 : (i : ℝ) < m := by linarith
    exact_mod_cast h5
  exact ⟨fun i hi => by linarith [(abs_lt.1 (h3 i hi)).2], fun i hi => by linarith [(abs_lt.1 (h3 i hi)).1]⟩

theorem le_of_tendsto_below {ι : Type*} {l : Filter ι} [l.NeBot] {a b : ι → X} {x y : X} {ε : ι → ℝ}
    (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) (hε : Tendsto ε l (𝓝 0))
    (h : ∀ᶠ j in l, Below χ (ε j) (a j) (b j)) : x ≤ y := by
  refine hχ.le x y fun i => ?_
  have h1 : Tendsto (fun j => χ i (b j) + ε j) l (𝓝 (χ i y + 0)) := (((hχ.cont i).tendsto y).comp hb).add hε
  rw [add_zero] at h1
  refine le_of_tendsto_of_tendsto (((hχ.cont i).tendsto x).comp ha) h1 ?_
  have h2 : Tendsto (fun j => ((i : ℝ) + 1) * ε j) l (𝓝 (((i : ℝ) + 1) * 0)) := hε.const_mul _
  rw [mul_zero] at h2
  filter_upwards [h, h2.eventually_le_const one_pos] with j hj hj'
  exact hj i hj'

end Partial

variable [Lattice X] [BoundedOrder X] [CompactSpace X] [OrderClosedTopology X] (hχ : IsDetermining χ)
include hχ

/-- **Lemma 2.1.** -/
theorem exists_interp {ε' : ℝ} (hε' : 0 < ε') : ∃ ε > 0, Interp χ ε ε' := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ n : ℕ, ¬ Interp χ (1 / ((n : ℝ) + 1)) ε' := fun n => hcon _ (by positivity)
  unfold Interp at h0
  push Not at h0
  choose A B hAB hc using h0
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Filter.hyperfilter_le_cofinite
  have hlim : ∀ a : ℕ → X, ∃ x, Tendsto a 𝒰 (𝓝 x) := fun a => by
    obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds'.1 isCompact_univ (𝒰.map a) Filter.univ_mem
    exact ⟨x, hx⟩
  have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) 𝒰 (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left h𝒰
  -- the sets of the limits
  obtain ⟨c, hcA, hcB⟩ := exists_between_sets
    (A := {x | ∃ a : ℕ → X, (∀ᶠ n in (𝒰 : Filter ℕ), a n ∈ A n) ∧ Tendsto a 𝒰 (𝓝 x)})
    (B := {x | ∃ b : ℕ → X, (∀ᶠ n in (𝒰 : Filter ℕ), b n ∈ B n) ∧ Tendsto b 𝒰 (𝓝 x)}) (by
      rintro x ⟨a, ha, hax⟩ y ⟨b, hb, hby⟩
      refine le_of_tendsto_below hχ hax hby hε ?_
      filter_upwards [ha, hb] with n h1 h2 using hAB n _ h1 _ h2)
  have key : ∀ᶠ n in (𝒰 : Filter ℕ), (∃ a ∈ A n, ¬ Below χ ε' a c) ∨ ∃ b ∈ B n, ¬ Below χ ε' c b :=
    Filter.Eventually.of_forall fun n => by
      by_cases h1 : ∀ a ∈ A n, Below χ ε' a c
      · exact Or.inr (hc n c h1)
      · push Not at h1
        exact Or.inl h1
  rcases Ultrafilter.eventually_or.1 key with h1 | h1
  · have h2 : ∀ n, ∃ a, (∃ a ∈ A n, ¬ Below χ ε' a c) → a ∈ A n ∧ ¬ Below χ ε' a c := fun n => by
      by_cases h : ∃ a ∈ A n, ¬ Below χ ε' a c
      · obtain ⟨a, ha⟩ := h
        exact ⟨a, fun _ => ha⟩
      · exact ⟨⊥, fun h' => absurd h' h⟩
    choose a ha using h2
    obtain ⟨x, hx⟩ := hlim a
    have h3 := hcA x ⟨a, h1.mono fun n hn => (ha n hn).1, hx⟩
    obtain ⟨n, hn, hn'⟩ := (h1.and (hx.eventually (eventually_below hχ hε' x))).exists
    refine (ha n hn).2 fun i hi => ?_
    have h4 := hn'.1 i hi
    have h5 := hχ.mono i h3
    linarith
  · have h2 : ∀ n, ∃ b, (∃ b ∈ B n, ¬ Below χ ε' c b) → b ∈ B n ∧ ¬ Below χ ε' c b := fun n => by
      by_cases h : ∃ b ∈ B n, ¬ Below χ ε' c b
      · obtain ⟨b, hb⟩ := h
        exact ⟨b, fun _ => hb⟩
      · exact ⟨⊥, fun h' => absurd h' h⟩
    choose b hb using h2
    obtain ⟨x, hx⟩ := hlim b
    have h3 := hcB x ⟨b, h1.mono fun n hn => (hb n hn).1, hx⟩
    obtain ⟨n, hn, hn'⟩ := (h1.and (hx.eventually (eventually_below hχ hε' x))).exists
    refine (hb n hn).2 fun i hi => ?_
    have h4 := hn'.2 i hi
    have h5 := hχ.mono i h3
    linarith

end Top

/-- The scales `ε_0, …, ε_{H+1}`. -/
structure Scales (χ : ℕ → X → ℝ) (δ : ℝ) (H : ℕ) (ε : ℕ → ℝ) : Prop where
  pos : ∀ r, 0 < ε r
  top : ε (H + 1) ≤ δ / 2
  two : ∀ r ≤ H, 2 * ε r ≤ ε (r + 1)
  interp : ∀ r ≤ H, Interp χ (ε r) (ε (r + 1))

theorem exists_scales [TopologicalSpace X] [Lattice X] [BoundedOrder X] [CompactSpace X] [OrderClosedTopology X]
    (hχ : IsDetermining χ) {δ : ℝ} (hδ : 0 < δ) (H : ℕ) : ∃ ε, Scales χ δ H ε := by
  have h1 : ∀ x : {x : ℝ // 0 < x}, ∃ y : {y : ℝ // 0 < y}, 2 * (y : ℝ) ≤ x ∧ Interp χ y x := fun x => by
    obtain ⟨ε, hε, h2⟩ := exists_interp hχ x.2
    refine ⟨⟨min ε (x / 2), lt_min hε (half_pos x.2)⟩, ?_, h2.mono (min_le_left _ _)⟩
    have := min_le_right ε ((x : ℝ) / 2)
    dsimp only
    linarith
  choose f hf1 hf2 using h1
  let e : ℕ → {x : ℝ // 0 < x} := fun n => Nat.rec ⟨δ / 2, half_pos hδ⟩ (fun _ x => f x) n
  have he : ∀ n, e (n + 1) = f (e n) := fun n => rfl
  have h3 : ∀ r ≤ H, H + 1 - r = (H + 1 - (r + 1)) + 1 := fun r hr => by omega
  let ε : ℕ → ℝ := fun r => (e (H + 1 - r)).1
  have hε : ∀ r, 0 < ε r := fun r => (e (H + 1 - r)).2
  refine ⟨ε, hε, ?_, fun r hr => ?_, fun r hr => ?_⟩
  · dsimp only [ε]
    rw [Nat.sub_self]
    exact le_rfl
  · dsimp only [ε]
    rw [h3 r hr, he]
    exact hf1 _
  · dsimp only [ε]
    rw [h3 r hr, he]
    exact hf2 _

section Scales

variable {δ : ℝ} {H : ℕ} {ε : ℕ → ℝ} (h : Scales χ δ H ε)
include h

theorem Scales.mono {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ H + 1) : ε r ≤ ε s := by
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ s hrs ih =>
    have h1 := ih (by omega)
    have h2 := h.two s (by omega)
    have h3 := h.pos s
    linarith

theorem Scales.le_half {r : ℕ} (hr : r ≤ H + 1) : ε r ≤ δ / 2 := (h.mono hr le_rfl).trans h.top

theorem Scales.sum_le {n : ℕ} (hn : n ≤ H) : ∑ r ∈ Finset.range n, ε (r + 2) ≤ 2 * ε (n + 1) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    have := h.pos (0 + 1)
    linarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    have h2 := h.two (n + 1) hn
    linarith

end Scales

end FinInv.CompLat
