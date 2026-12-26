import FinInv.CompLatScale

/-!
# The finite lattices `ℒ(k, N)`

* `finite_FL`: the lattice `ℒ(k, N)` is finite.
* `le_pt_iff`, `pt_le_iff`: `L ≤ ⟨z⟩_t` if and only if `q ≤ 𝖦_t(z)` for all `q ∈ L`, and `⟨z⟩_t ≤ L` if and only if
  `𝖦_t(z) ∈ L`.
* `pt_mono`, `pt_bot`, `pt_top`, `nontrivial_FL`: `⟨z⟩_t` is increasing in `z` and in `t`, `⟨0⟩_t = ⊥` and
  `⟨1⟩_t = ⊤`, and `⊥ ≠ ⊤` if `k, N ≥ 1`.
* `below_of_gridPt_le`: if `𝖦_s(a) ≤ 𝖦_t(b)` in `Q`, and `k ε ≥ 1` and `N ε ≥ 2`, then `a ⪯_ε b`.
* `exists_shift_const`: for `z ∈ X` there is `t` such that `⟨z'⟩_t = ⟨z⟩_t` for all `z'` in a neighbourhood of `z`.
* `exists_shift_max`: for `z ∈ X` there is a largest element `⟨z⟩_t`.
* `Good`, `pt_le_of_good`: the shift `t` is good for `c` if the fractional parts of the numbers `N χ_i(c) + t` are at
  least `β`. For `β = 2 N δ`, `2 k δ ≤ 1` and `c ⪯_{2δ} z` this implies `⟨c⟩_t ≤ ⟨z⟩_t`.
* `card_not_good`: at most `k (β u + 1)` of the shifts `(j + 1/2)/u`, `0 ≤ j < u`, are not good for `c`. For one `i`
  the numbers `N χ_i(c) + (j + 1/2)/u` have fractional parts whose integer parts after multiplication by `u` are
  pairwise different.
-/

namespace FinInv.CompLat

open Filter Topology

universe u

variable {X : Type u} {χ : ℕ → X → ℝ} {k N : ℕ}

section Cuts

theorem pt_le_iff {t : Shift} {z : X} {L : FL χ k N} : pt χ k N t z ≤ L ↔ ⟨gridPt χ k N t z, t, z, rfl⟩ ∈ L.left :=
  DedekindCut.principal_le_iff

theorem le_pt_iff {t : Shift} {z : X} {L : FL χ k N} :
    L ≤ pt χ k N t z ↔ ∀ q ∈ L.left, (q : Fin k → ℕ) ≤ gridPt χ k N t z := by
  refine DedekindCut.le_principal_iff.trans ?_
  rw [← DedekindCut.upperBounds_left]
  exact Iff.rfl

theorem pt_le_pt_iff {t t' : Shift} {z z' : X} :
    pt χ k N t z ≤ pt χ k N t' z' ↔ gridPt χ k N t z ≤ gridPt χ k N t' z' := DedekindCut.principal_le_principal

end Cuts

section Order

variable [TopologicalSpace X] [PartialOrder X] [BoundedOrder X] (hχ : IsDetermining χ)

include hχ in
theorem IsDetermining.nonneg (i : ℕ) (z : X) : 0 ≤ χ i z := by
  rw [← hχ.bot i]
  exact hχ.mono i bot_le

include hχ in
theorem IsDetermining.le_one (i : ℕ) (z : X) : χ i z ≤ 1 := by
  rw [← hχ.top i]
  exact hχ.mono i le_top

include hχ in
theorem IsDetermining.arg_nonneg (N i : ℕ) (t : Shift) (z : X) : 0 ≤ N * χ i z + t :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg N) (hχ.nonneg i z)) t.2.1

include hχ in
theorem gridPt_le (t : Shift) (z : X) (i : Fin k) : gridPt χ k N t z i ≤ N := by
  refine Nat.lt_succ_iff.1 ((Nat.floor_lt (hχ.arg_nonneg N i t z)).2 ?_)
  have h1 := mul_le_mul_of_nonneg_left (hχ.le_one i z) (Nat.cast_nonneg (α := ℝ) N)
  have h2 := t.2.2
  push_cast
  linarith

include hχ in
theorem finite_Grid : (Grid χ k N).Finite := by
  refine (Set.finite_Iic fun _ : Fin k => N).subset ?_
  rintro _ ⟨t, z, rfl⟩
  exact fun i => gridPt_le hχ t z i

include hχ in
theorem finite_FL : Finite (FL χ k N) := by
  have _ : Finite ↥(Grid χ k N) := (finite_Grid hχ).to_subtype
  exact Finite.of_injective (fun L : FL χ k N => L.left) fun _ _ h => DedekindCut.ext h

include hχ in
theorem pt_mono {t t' : Shift} (ht : t ≤ t') {z z' : X} (hz : z ≤ z') : pt χ k N t z ≤ pt χ k N t' z' :=
  pt_le_pt_iff.2 fun i => Nat.floor_le_floor (add_le_add
    (mul_le_mul_of_nonneg_left (hχ.mono i hz) (Nat.cast_nonneg N)) ht)

include hχ in
theorem gridPt_bot (t : Shift) (i : Fin k) : gridPt χ k N t ⊥ i = 0 := by
  unfold gridPt
  rw [hχ.bot, mul_zero, zero_add]
  exact Nat.floor_eq_zero.2 t.2.2

include hχ in
theorem gridPt_top (t : Shift) (i : Fin k) : gridPt χ k N t ⊤ i = N := by
  unfold gridPt
  rw [hχ.top, mul_one]
  refine (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg N) t.2.1)).2 ⟨?_, ?_⟩
  · linarith [t.2.1]
  · linarith [t.2.2]

include hχ in
theorem pt_bot (t : Shift) : pt χ k N t ⊥ = ⊥ := by
  refine le_bot_iff.1 (pt_le_iff.2 ?_)
  rw [← DedekindCut.lowerBounds_right]
  intro q _ i
  change gridPt χ k N t ⊥ i ≤ _
  rw [gridPt_bot hχ]
  exact Nat.zero_le _

include hχ in
theorem pt_top (t : Shift) : pt χ k N t ⊤ = ⊤ := by
  refine top_le_iff.1 (le_pt_iff.2 fun q _ i => ?_)
  obtain ⟨s, z, h⟩ := q.2
  rw [gridPt_top hχ, ← h]
  exact gridPt_le hχ s z i

/-- The shift `0`. -/
def zeroShift : Shift := ⟨0, le_rfl, one_pos⟩

include hχ in
theorem nontrivial_FL (hk : 1 ≤ k) (hN : 1 ≤ N) : Nontrivial (FL χ k N) := by
  refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
  rw [← pt_bot hχ zeroShift, ← pt_top hχ zeroShift] at h
  have h1 : gridPt χ k N zeroShift ⊤ ⟨0, hk⟩ ≤ gridPt χ k N zeroShift ⊥ ⟨0, hk⟩ := pt_le_pt_iff.1 h.ge ⟨0, hk⟩
  rw [gridPt_bot hχ, gridPt_top hχ] at h1
  omega

include hχ in
theorem below_of_gridPt_le {ε : ℝ} (hk : 1 ≤ ε * k) (hN : 2 ≤ ε * N) {s t : Shift} {a b : X}
    (h : gridPt χ k N s a ≤ gridPt χ k N t b) : Below χ ε a b := fun i hi => by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hε : 0 < ε := by
    by_contra h1
    nlinarith [not_lt.1 h1]
  have h1 : i < k := by
    have h2 : (i : ℝ) + 1 ≤ k := by
      by_contra h3
      nlinarith [not_le.1 h3]
    have h3 : (i : ℝ) < k := by linarith
    exact_mod_cast h3
  have h2 : (⌊N * χ i a + s⌋₊ : ℝ) ≤ ⌊N * χ i b + t⌋₊ := by exact_mod_cast h ⟨i, h1⟩
  have h3 := Nat.lt_floor_add_one (N * χ i a + (s : ℝ))
  have h4 := Nat.floor_le (hχ.arg_nonneg N i t b)
  have h5 := s.2.1
  have h6 := t.2.2
  by_contra h7
  nlinarith [not_le.1 h7]

/-- The property (P5). -/
theorem below_of_pt_le (hχ : IsDetermining χ) {ε : ℝ} (hk : 1 ≤ ε * k) (hN : 2 ≤ ε * N) {s t : Shift} {a b : X}
    (h : pt χ k N s a ≤ pt χ k N t b) : Below χ ε a b := below_of_gridPt_le hχ hk hN (pt_le_pt_iff.1 h)

include hχ in
/-- For every `z` there is a shift `t` for which `⟨z'⟩_t` is constant near `z`. -/
theorem exists_shift_const (k N : ℕ) (z : X) : ∃ t : Shift, ∀ᶠ z' in 𝓝 z, pt χ k N t z' = pt χ k N t z := by
  -- the shifts for which some `N χ_i(z) + t` is an integer
  have h1 : (⋃ i : Fin k, ⋃ m ∈ Finset.range (N + 2), {t : ℝ | N * χ i z + t = m}).Finite := by
    refine Set.finite_iUnion fun i => Set.Finite.biUnion (Finset.finite_toSet _) fun m _ => ?_
    refine (Set.finite_singleton ((m : ℝ) - N * χ i z)).subset fun t ht => ?_
    have h2 : N * χ i z + t = m := ht
    exact eq_sub_of_add_eq' h2
  obtain ⟨t, ht, ht'⟩ := ((Set.Ico_infinite (zero_lt_one (α := ℝ))).sdiff h1).nonempty
  refine ⟨⟨t, ht⟩, ?_⟩
  have h2 : ∀ i : Fin k, ∀ᶠ z' in 𝓝 z, ⌊N * χ i z' + t⌋₊ = ⌊N * χ i z + t⌋₊ := fun i => by
    have h3 : 0 ≤ N * χ i z + t := hχ.arg_nonneg N i ⟨t, ht⟩ z
    have h4 : (⌊N * χ i z + t⌋₊ : ℝ) < N * χ i z + t := by
      refine lt_of_le_of_ne (Nat.floor_le h3) fun h5 => ht' ?_
      refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨⌊N * χ i z + t⌋₊, Finset.mem_range.2 ?_, h5.symm⟩⟩
      have h6 : gridPt χ k N ⟨t, ht⟩ z i ≤ N := gridPt_le hχ _ z i
      exact lt_of_le_of_lt h6 (by omega)
    have h5 := Nat.lt_floor_add_one (N * χ i z + t)
    have h6 : Tendsto (fun z' => N * χ i z' + t) (𝓝 z) (𝓝 (N * χ i z + t)) :=
      (((hχ.cont i).tendsto z).const_mul _).add_const _
    filter_upwards [h6.eventually_const_lt h4, h6.eventually_lt_const h5] with z' h7 h8
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans h7.le)).2 ⟨h7.le, h8⟩
  filter_upwards [Filter.eventually_all.2 h2] with z' hz'
  have h3 : gridPt χ k N ⟨t, ht⟩ z' = gridPt χ k N ⟨t, ht⟩ z := funext hz'
  exact le_antisymm (pt_le_pt_iff.2 h3.le) (pt_le_pt_iff.2 h3.ge)

include hχ in
/-- For every `z` there is a largest element `⟨z⟩_t`. -/
theorem exists_shift_max (k N : ℕ) (z : X) : ∃ t : Shift, ∀ s : Shift, pt χ k N s z ≤ pt χ k N t z := by
  have _ : Finite (FL χ k N) := finite_FL hχ
  have _ : Nonempty Shift := ⟨zeroShift⟩
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (Set.toFinite (Set.range fun t => pt χ k N t z)).exists_maximal (Set.range_nonempty _)
  refine ⟨t, fun s => ?_⟩
  rcases le_total s t with h | h
  · exact pt_mono hχ h le_rfl
  · exact ht ⟨s, rfl⟩ (pt_mono hχ h le_rfl)

end Order

/-! ### Good shifts -/

/-- The shift `t` is good for `c`. -/
def Good (χ : ℕ → X → ℝ) (k N : ℕ) (β : ℝ) (t : Shift) (c : X) : Prop :=
  ∀ i : Fin k, (⌊N * χ i c + t⌋₊ : ℝ) + β ≤ N * χ i c + t

theorem pt_le_of_good {δ : ℝ} (hδ : 0 ≤ δ) (hk : (k : ℝ) * (2 * δ) ≤ 1) {t : Shift} {c z : X}
    (ht : Good χ k N (N * (2 * δ)) t c) (h : Below χ (2 * δ) c z) : pt χ k N t c ≤ pt χ k N t z := by
  refine pt_le_pt_iff.2 fun i => ?_
  change ⌊N * χ i c + t⌋₊ ≤ ⌊N * χ i z + t⌋₊
  refine Nat.le_floor ?_
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.2
  have h2 := h i ((mul_le_mul_of_nonneg_right h1 (by linarith)).trans hk)
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) N)
  have h4 := ht i
  linarith

/-- The shift `(j + 1/2)/u`. -/
noncomputable def shiftOf {u : ℕ} (j : Fin u) : Shift := ⟨((j : ℝ) + 1 / 2) / u, by
  have hu : (0 : ℝ) < u := by exact_mod_cast j.pos
  have h1 : ((j : ℕ) : ℝ) + 1 ≤ u := by exact_mod_cast j.2
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hu]
  linarith⟩

open Classical in
theorem card_fract {u : ℕ} {y β : ℝ} (hy : 0 ≤ y) (hβ : 0 ≤ β) :
    ((Finset.univ.filter fun j : Fin u => ¬ (⌊y + shiftOf j⌋₊ : ℝ) + β ≤ y + shiftOf j).card : ℝ) ≤ β * u + 1 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  let w : Fin u → ℝ := fun j => y + shiftOf j
  have hw : ∀ j, 0 ≤ w j := fun j => add_nonneg hy (shiftOf j).2.1
  let f : Fin u → ℕ := fun j => ⌊(w j - ⌊w j⌋₊) * u⌋₊
  have hv : ∀ j, 0 ≤ (w j - ⌊w j⌋₊) * u := fun j => mul_nonneg (sub_nonneg.2 (Nat.floor_le (hw j))) hu'.le
  have h1 : (Finset.univ.filter fun j : Fin u => ¬ (⌊w j⌋₊ : ℝ) + β ≤ w j).card ≤ (Finset.range ⌈β * u⌉₊).card := by
    refine Finset.card_le_card_of_injOn f (fun j hj => ?_) fun j _ l _ hjl => ?_
    · have h2 := not_le.1 (Finset.mem_filter.1 hj).2
      refine Finset.mem_coe.2 (Finset.mem_range.2 ((Nat.floor_lt (hv j)).2 (lt_of_lt_of_le ?_ (Nat.le_ceil _))))
      exact mul_lt_mul_of_pos_right (by linarith) hu'
    · -- the integer parts are `⌊y u + 1/2⌋ + j` modulo `u`
      have h2 : ∀ j : Fin u, (f j : ℤ) = ⌊y * u + 1 / 2⌋ + (j : ℕ) - (⌊w j⌋₊ * u : ℕ) := fun j => by
        have h3 : (w j - ⌊w j⌋₊) * u = y * u + 1 / 2 + ((j : ℕ) : ℝ) - ((⌊w j⌋₊ * u : ℕ) : ℝ) := by
          have h4 : ((shiftOf j : Shift) : ℝ) * u = (j : ℝ) + 1 / 2 := div_mul_cancel₀ _ hu'.ne'
          push_cast
          change (y + shiftOf j - _) * u = _
          rw [sub_mul, add_mul, h4]
          ring
        change ((⌊(w j - ⌊w j⌋₊) * u⌋₊ : ℕ) : ℤ) = _
        rw [Int.natCast_floor_eq_floor (hv j), h3, Int.floor_sub_natCast, Int.floor_add_natCast]
      have h3 : ((f j : ℕ) : ℤ) = f l := by exact_mod_cast hjl
      rw [h2, h2] at h3
      have h4 : (u : ℤ) ∣ (j : ℕ) - (l : ℕ) := ⟨(⌊w j⌋₊ : ℤ) - ⌊w l⌋₊, by
        push_cast at h3
        linear_combination h3⟩
      have h5 : ((j : ℕ) : ℤ) - (l : ℕ) = 0 := Int.eq_zero_of_abs_lt_dvd h4 (by
        have h6 := j.2
        have h7 := l.2
        rw [abs_lt]
        constructor <;> omega)
      exact Fin.ext (by omega)
  have h2 : (((Finset.univ.filter fun j : Fin u => ¬ (⌊w j⌋₊ : ℝ) + β ≤ w j).card : ℕ) : ℝ) ≤ ⌈β * u⌉₊ := by
    rw [Finset.card_range] at h1
    exact_mod_cast h1
  exact h2.trans (Nat.ceil_lt_add_one (mul_nonneg hβ hu'.le)).le

open Classical in
theorem card_not_good [TopologicalSpace X] [PartialOrder X] [BoundedOrder X] (hχ : IsDetermining χ) {u : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (c : X) :
    ((Finset.univ.filter fun j : Fin u => ¬ Good χ k N β (shiftOf j) c).card : ℝ) ≤ k * (β * u + 1) := by
  have h1 : (Finset.univ.filter fun j : Fin u => ¬ Good χ k N β (shiftOf j) c) ⊆ Finset.univ.biUnion fun i : Fin k =>
      Finset.univ.filter fun j : Fin u => ¬ (⌊N * χ i c + shiftOf j⌋₊ : ℝ) + β ≤ N * χ i c + shiftOf j := fun j hj => by
    have h2 := (Finset.mem_filter.1 hj).2
    unfold Good at h2
    push Not at h2
    obtain ⟨i, hi⟩ := h2
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨Finset.mem_univ j, not_le.2 hi⟩⟩
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  have h3 : ((Finset.univ.filter fun j : Fin u => ¬ Good χ k N β (shiftOf j) c).card : ℝ) ≤
      ∑ i : Fin k, ((Finset.univ.filter fun j : Fin u =>
        ¬ (⌊N * χ i c + shiftOf j⌋₊ : ℝ) + β ≤ N * χ i c + shiftOf j).card : ℝ) := by exact_mod_cast h2
  have h4 : ∀ i ∈ (Finset.univ : Finset (Fin k)), ((Finset.univ.filter fun j : Fin u =>
      ¬ (⌊N * χ i c + shiftOf j⌋₊ : ℝ) + β ≤ N * χ i c + shiftOf j).card : ℝ) ≤ β * u + 1 := fun i _ =>
    card_fract (mul_nonneg (Nat.cast_nonneg N) (hχ.nonneg i c)) hβ
  refine h3.trans ((Finset.sum_le_sum h4).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end FinInv.CompLat
