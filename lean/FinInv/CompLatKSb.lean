import FinInv.CompLatKSa

/-!
# Abelian Kadison-Singer algebras

`corollary14 : stmt_corollary14` (`FinInv/SpecCompLatKS.lean`): **Corollary 1.4** of T. S. Tomar, "Compact lattices of
invariant subspaces", version 3.

* `KX Z`: the disjoint union of `Z` and two isolated points `0` and `1`, with the order in which `0` is the least and
  `1` the greatest element and the points of `Z` are pairwise incomparable. `isCompactOrderedLattice_KX`.
* `not_splitting_triple`: a set that contains three points of `Z` is not splitting, because at most one point of `Z`
  is above a given `p > 0`, and at most one is below a given `q < 1`.
* `Tri Z r n`: the compact space of the triples of points of `Z` with pairwise distances at least `r/(n+1)`. `tset`: the
  set of the three points of a triple. Theorem 8.4 is applied to these families; every triple of different points
  belongs to `Tri Z r n` for large `n`. The paper uses Corollary 8.5, on all nonsplitting sets, instead.
* `kadisonSinger_of`: the algebra `𝒲(T)` is a Kadison-Singer algebra. Let `𝒟` be a reflexive algebra that contains
  `𝒲(T)` with `𝒟 ∩ 𝒟* = 𝒲(T) ∩ 𝒲(T)*`. If `Lat 𝒟` contains three nontrivial subspaces, then `𝒟 ⊆ 𝒲(T)`. Otherwise its
  nontrivial elements are among two subspaces, and the operator of `exists_comm_two` for these two belongs to
  `𝒟 ∩ 𝒟* = ℂ 1`, a contradiction.
* `algL_pair_ne`: for the same reason two subspaces do not suffice.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open ISP Topology TopologicalSpace

universe u

/-! ### The lattice -/

/-- The disjoint union of `Z` and the two points `0` (`inr false`) and `1` (`inr true`). -/
def KX (Z : Type u) : Type u := Z ⊕ Bool

section Lattice

variable {Z : Type u}

/-- The least element. -/
def kbot : KX Z := Sum.inr false

/-- The greatest element. -/
def ktop : KX Z := Sum.inr true

/-- The points of `Z`. -/
def kin (z : Z) : KX Z := Sum.inl z

theorem kbot_ne_ktop : (kbot : KX Z) ≠ ktop := fun h => Bool.false_ne_true (Sum.inr.inj h)

theorem kin_ne_kbot (z : Z) : kin z ≠ kbot := Sum.inl_ne_inr

theorem kin_ne_ktop (z : Z) : kin z ≠ ktop := Sum.inl_ne_inr

instance : PartialOrder (KX Z) where
  le a b := a = b ∨ a = kbot ∨ b = ktop
  le_refl _ := Or.inl rfl
  le_trans a b c h1 h2 := by
    rcases h1 with rfl | h1 | h1
    · exact h2
    · exact Or.inr (Or.inl h1)
    · rcases h2 with rfl | h2 | h2
      · exact Or.inr (Or.inr h1)
      · exact absurd (h2.symm.trans h1) kbot_ne_ktop
      · exact Or.inr (Or.inr h2)
  le_antisymm a b h1 h2 := by
    rcases h1 with h1 | h1 | h1
    · exact h1
    · rcases h2 with h2 | h2 | h2
      · exact h2.symm
      · exact h1.trans h2.symm
      · exact absurd (h1.symm.trans h2) kbot_ne_ktop
    · rcases h2 with h2 | h2 | h2
      · exact h2.symm
      · exact absurd (h2.symm.trans h1) kbot_ne_ktop
      · exact h2.trans h1.symm

theorem kx_le {a b : KX Z} : a ≤ b ↔ a = b ∨ a = kbot ∨ b = ktop := Iff.rfl

theorem kbot_le (a : KX Z) : kbot ≤ a := Or.inr (Or.inl rfl)

theorem le_ktop (a : KX Z) : a ≤ ktop := Or.inr (Or.inr rfl)

theorem kin_le_kin {z w : Z} (h : kin z ≤ kin w) : z = w := by
  rcases h with h | h | h
  · exact Sum.inl.inj h
  · exact absurd h (kin_ne_kbot z)
  · exact absurd h (kin_ne_ktop w)

instance : Nontrivial (KX Z) := ⟨⟨kbot, ktop, kbot_ne_ktop⟩⟩

/-- Every point is `0`, `1` or a point of `Z`. -/
theorem kx_cases (a : KX Z) : a = kbot ∨ a = ktop ∨ ∃ z, a = kin z := by
  rcases a with z | (_ | _)
  · exact Or.inr (Or.inr ⟨z, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

variable [TopologicalSpace Z]

instance : TopologicalSpace (KX Z) := inferInstanceAs (TopologicalSpace (Z ⊕ Bool))

theorem isEmbedding_kin : IsEmbedding (kin : Z → KX Z) := IsEmbedding.inl

variable [CompactSpace Z] [MetrizableSpace Z]

theorem isCompactOrderedLattice_KX : IsCompactOrderedLattice (KX Z) := by
  have hc : CompactSpace (KX Z) := inferInstanceAs (CompactSpace (Z ⊕ Bool))
  have ht : T2Space (KX Z) := inferInstanceAs (T2Space (Z ⊕ Bool))
  have hs : SecondCountableTopology (KX Z) := by
    have _ : SecondCountableTopology Z := by
      let _ := metrizableSpaceMetric Z
      exact inferInstance
    exact inferInstanceAs (SecondCountableTopology (Z ⊕ Bool))
  refine ⟨hc, metrizableSpace_of_t3_secondCountable _, ?_, fun a b => ?_, fun a b => ?_⟩
  · have h1 : {p : KX Z × KX Z | p.1 ≤ p.2} = {p | p.1 = p.2} ∪ ({p | p.1 = kbot} ∪ {p | p.2 = ktop}) := rfl
    rw [h1]
    exact (isClosed_eq continuous_fst continuous_snd).union ((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_snd continuous_const))
  · by_cases h1 : a ≤ b
    · exact ⟨b, by rintro x (rfl | rfl); exacts [h1, le_rfl], fun d hd => hd (Set.mem_insert_of_mem _ rfl)⟩
    by_cases h2 : b ≤ a
    · exact ⟨a, by rintro x (rfl | rfl); exacts [le_rfl, h2], fun d hd => hd (Set.mem_insert _ _)⟩
    refine ⟨ktop, fun x _ => le_ktop x, fun d hd => ?_⟩
    have h3 : a ≤ d := hd (Set.mem_insert _ _)
    have h4 : b ≤ d := hd (Set.mem_insert_of_mem _ rfl)
    rcases h3 with h3 | h3 | h3
    · exact absurd (h3 ▸ h4) h2
    · exact absurd (h3 ▸ kbot_le b) h1
    · exact h3 ▸ le_rfl
  · by_cases h1 : a ≤ b
    · exact ⟨a, by rintro x (rfl | rfl); exacts [le_rfl, h1], fun d hd => hd (Set.mem_insert _ _)⟩
    by_cases h2 : b ≤ a
    · exact ⟨b, by rintro x (rfl | rfl); exacts [h2, le_rfl], fun d hd => hd (Set.mem_insert_of_mem _ rfl)⟩
    refine ⟨kbot, fun x _ => kbot_le x, fun d hd => ?_⟩
    have h3 : d ≤ a := hd (Set.mem_insert _ _)
    have h4 : d ≤ b := hd (Set.mem_insert_of_mem _ rfl)
    rcases h3 with h3 | h3 | h3
    · exact absurd (h3 ▸ h4) h1
    · exact h3 ▸ le_rfl
    · exact absurd (h3 ▸ le_ktop b) h2

/-- **Three points of `Z`** form a nonsplitting set. -/
theorem not_splitting_triple {S : Set (KX Z)} {a b c : Z} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : kin a ∈ S)
    (hb : kin b ∈ S) (hc : kin c ∈ S) : ¬ SplittingSet S := by
  rintro ⟨p, q, hp, hq, hS⟩
  have h1 : ∀ {z w}, p ≤ kin z → p ≤ kin w → z = w := fun {z w} h1 h2 => by
    rcases h1 with h1 | h1 | h1
    · exact kin_le_kin (h1 ▸ h2)
    · exact absurd (fun x => h1 ▸ kbot_le x) hp
    · exact absurd h1 (kin_ne_ktop z)
  have h2 : ∀ {z w}, kin z ≤ q → kin w ≤ q → z = w := fun {z w} h1 h2 => by
    rcases h1 with h1 | h1 | h1
    · exact (kin_le_kin (h1 ▸ h2)).symm
    · exact absurd h1 (kin_ne_kbot z)
    · exact absurd (fun x => h1 ▸ le_ktop x) hq
  rcases hS _ ha with ha | ha <;> rcases hS _ hb with hb | hb <;> rcases hS _ hc with hc | hc
  · exact hab (h1 ha hb)
  · exact hab (h1 ha hb)
  · exact hac (h1 ha hc)
  · exact hbc (h2 hb hc)
  · exact hbc (h1 hb hc)
  · exact hac (h2 ha hc)
  · exact hab (h2 ha hb)
  · exact hab (h2 ha hb)

end Lattice

/-! ### The families of triples -/

section Triples

variable {Z : Type u} [MetricSpace Z]

/-- The triples with pairwise distances at least `r/(n+1)`. -/
def Tri (Z : Type u) [MetricSpace Z] (r : ℝ) (n : ℕ) : Type u :=
  {t : Z × Z × Z // r / ((n : ℝ) + 1) ≤ dist t.1 t.2.1 ∧ r / ((n : ℝ) + 1) ≤ dist t.1 t.2.2 ∧
    r / ((n : ℝ) + 1) ≤ dist t.2.1 t.2.2}

instance (r : ℝ) (n : ℕ) : TopologicalSpace (Tri Z r n) := inferInstanceAs (TopologicalSpace {_t : Z × Z × Z // _})

theorem compactSpace_tri [CompactSpace Z] (r : ℝ) (n : ℕ) : CompactSpace (Tri Z r n) := by
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  exact (isClosed_le continuous_const (continuous_fst.dist (continuous_fst.comp continuous_snd))).inter
    ((isClosed_le continuous_const (continuous_fst.dist (continuous_snd.comp continuous_snd))).inter
      (isClosed_le continuous_const ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))))

/-- The set of the three points. -/
def tset (r : ℝ) (n : ℕ) (t : Tri Z r n) : Set (KX Z) := {kin t.1.1, kin t.1.2.1, kin t.1.2.2}

theorem lowerHemi_tset (r : ℝ) (n : ℕ) : LowerHemi (tset (Z := Z) r n) := fun U hU => by
  have h1 : ∀ g : Tri Z r n → Z, Continuous g → IsOpen {t | kin (g t) ∈ U} := fun g hg =>
    hU.preimage (isEmbedding_kin.continuous.comp hg)
  have h2 : {t : Tri Z r n | (tset r n t ∩ U).Nonempty} = {t | kin t.1.1 ∈ U} ∪ ({t | kin t.1.2.1 ∈ U} ∪
      {t | kin t.1.2.2 ∈ U}) := by
    ext t
    constructor
    · rintro ⟨x, hx, hxU⟩
      rcases hx with rfl | rfl | rfl
      · exact Or.inl hxU
      · exact Or.inr (Or.inl hxU)
      · exact Or.inr (Or.inr hxU)
    · rintro (h | h | h)
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr (Or.inl rfl), h⟩
      · exact ⟨_, Or.inr (Or.inr rfl), h⟩
  rw [h2]
  have h3 : Continuous (Subtype.val : Tri Z r n → Z × Z × Z) := continuous_subtype_val
  exact (h1 _ (continuous_fst.comp h3)).union ((h1 _ (continuous_fst.comp (continuous_snd.comp h3))).union
    (h1 _ (continuous_snd.comp (continuous_snd.comp h3))))

theorem ne_of_tri {r : ℝ} (hr : 0 < r) {n : ℕ} {a b : Z} (h : r / ((n : ℝ) + 1) ≤ dist a b) : a ≠ b :=
  dist_pos.1 (lt_of_lt_of_le (by positivity) h)

end Triples

/-! ### The algebra -/

section Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}

/-- The invariant subspaces of `𝒲(T)` are those of `T`. -/
theorem latOf_polyWOT : latOf (polyWOT T) = Lat T := by
  refine Set.Subset.antisymm (fun M hM => ⟨hM.1, hM.2 T fun s ε hε => ⟨Polynomial.X, fun p _ => ?_⟩⟩) fun M hM =>
    ⟨hM.1, fun A hA => polyWOT_subset H T hA M hM⟩
  rw [Polynomial.aeval_X, sub_self, _root_.zero_apply, inner_zero_right, norm_zero]
  exact hε

variable (hinf : ¬ FiniteDimensional ℂ H) (hdiag : diagOf (polyWOT T) = Set.range (fun c : ℂ => c • (1 : H →L[ℂ] H)))
include hinf hdiag

/-- **Two subspaces do not suffice.** The algebra of the operators that leave two nontrivial subspaces invariant
contains a self-adjoint operator that is not a multiple of `1`. -/
theorem algL_pair_ne {M₁ M₂ : Submodule ℂ H} (h1 : M₁ ∈ ntLat T) (h2 : M₂ ∈ ntLat T) : algL {M₁, M₂} ≠ polyWOT T := by
  intro h
  obtain ⟨R, hR, hR1, hR2, hR3⟩ := exists_comm_two hinf h1.1.1 h2.1.1 h1.2.1
  have h3 : R ∈ polyWOT T := by
    rw [← h]
    rintro M (rfl | rfl)
    · exact hR1
    · exact hR2
  have h4 : R ∈ diagOf (polyWOT T) := ⟨h3, by rwa [hR.adjoint_eq]⟩
  rw [hdiag] at h4
  obtain ⟨c, hc⟩ := h4
  exact hR3 c hc.symm

/-- **The algebra `𝒲(T)`** is a Kadison-Singer algebra. -/
theorem kadisonSinger_of (hne : (ntLat T).Nonempty)
    (h3 : ∀ M₁ ∈ ntLat T, ∀ M₂ ∈ ntLat T, ∀ M₃ ∈ ntLat T, M₁ ≠ M₂ → M₁ ≠ M₃ → M₂ ≠ M₃ →
      algL {M₁, M₂, M₃} = polyWOT T) (hrefl : ReflexiveAlg (polyWOT T)) : KadisonSinger (polyWOT T) := by
  refine ⟨hrefl, fun 𝒟 hD hsub hdD => ?_⟩
  have hlat : latOf 𝒟 ⊆ Lat T := fun M hM => by
    rw [← latOf_polyWOT]
    exact ⟨hM.1, fun A hA => hM.2 A (hsub hA)⟩
  refine Set.Subset.antisymm ?_ hsub
  by_cases hthree : ∃ M₁ ∈ latOf 𝒟 ∩ ntLat T, ∃ M₂ ∈ latOf 𝒟 ∩ ntLat T, ∃ M₃ ∈ latOf 𝒟 ∩ ntLat T,
      M₁ ≠ M₂ ∧ M₁ ≠ M₃ ∧ M₂ ≠ M₃
  · obtain ⟨M₁, m1, M₂, m2, M₃, m3, n1, n2, n3⟩ := hthree
    rw [← h3 M₁ m1.2 M₂ m2.2 M₃ m3.2 n1 n2 n3]
    rintro B hB M (rfl | rfl | rfl)
    · exact m1.1.2 B hB
    · exact m2.1.2 B hB
    · exact m3.1.2 B hB
  · exfalso
    -- two subspaces contain all nontrivial elements of `Lat 𝒟`
    obtain ⟨M₁, m1, M₂, m2, hall⟩ : ∃ M₁ ∈ ntLat T, ∃ M₂ ∈ ntLat T, ∀ M ∈ latOf 𝒟 ∩ ntLat T, M = M₁ ∨ M = M₂ := by
      by_cases h4 : ∃ M₁, M₁ ∈ latOf 𝒟 ∩ ntLat T
      · obtain ⟨M₁, m1⟩ := h4
        by_cases h5 : ∃ M₂ ∈ latOf 𝒟 ∩ ntLat T, M₁ ≠ M₂
        · obtain ⟨M₂, m2, n1⟩ := h5
          refine ⟨M₁, m1.2, M₂, m2.2, fun M hM => ?_⟩
          by_contra h6
          push Not at h6
          exact hthree ⟨M₁, m1, M₂, m2, M, hM, n1, h6.1.symm, h6.2.symm⟩
        · push Not at h5
          exact ⟨M₁, m1.2, M₁, m1.2, fun M hM => Or.inl (h5 M hM).symm⟩
      · push Not at h4
        obtain ⟨M, hM⟩ := hne
        exact ⟨M, hM, M, hM, fun N hN => absurd hN (h4 N)⟩
    obtain ⟨R, hR, hR1, hR2, hR3⟩ := exists_comm_two hinf m1.1.1 m2.1.1 m1.2.1
    have h4 : R ∈ 𝒟 := by
      rw [← hD]
      intro M hM x hx
      by_cases hb : M = ⊥
      · rw [hb] at hx ⊢
        rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
        exact Submodule.zero_mem _
      by_cases ht : M = ⊤
      · rw [ht]
        exact Submodule.mem_top
      rcases hall M ⟨hM, hlat hM, hb, ht⟩ with rfl | rfl
      · exact hR1 x hx
      · exact hR2 x hx
    have h5 : R ∈ diagOf 𝒟 := ⟨h4, by rwa [hR.adjoint_eq]⟩
    rw [hdD, hdiag] at h5
    obtain ⟨c, hc⟩ := h5
    exact hR3 c hc.symm

end Algebra

/-! ### The corollary -/

/-- **Corollary 1.4.** -/
theorem corollary14 : stmt_corollary14.{u} := by
  intro Z _ _ _ ⟨a, b, c, hab, hac, hbc⟩
  let _ := metrizableSpaceMetric Z
  obtain ⟨r, hr, r1, r2, r3⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ dist a b ∧ r ≤ dist a c ∧ r ≤ dist b c :=
    ⟨min (dist a b) (min (dist a c) (dist b c)), lt_min (dist_pos.2 hab) (lt_min (dist_pos.2 hac) (dist_pos.2 hbc)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hdiv : ∀ n : ℕ, r / ((n : ℝ) + 1) ≤ r := fun n => div_le_self hr.le (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  have _ : ∀ n, CompactSpace (Tri Z r n) := compactSpace_tri r
  have _ : ∀ n, Nonempty (Tri Z r n) := fun n =>
    ⟨⟨(a, b, c), (hdiv n).trans r1, (hdiv n).trans r2, (hdiv n).trans r3⟩⟩
  obtain ⟨T, hT, ⟨e, he, hgap, halg⟩, -, -, hred⟩ := theorem84 (KX Z) isCompactOrderedLattice_KX (Tri Z r)
    (tset r) (lowerHemi_tset r) (fun n t => not_splitting_triple (ne_of_tri hr t.2.1) (ne_of_tri hr t.2.2.1)
      (ne_of_tri hr t.2.2.2) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
    (fun n t => by
      have h1 : r / (((n + 1 : ℕ) : ℝ) + 1) ≤ r / ((n : ℝ) + 1) := by
        refine div_le_div_of_nonneg_left hr.le (by positivity) ?_
        push_cast
        linarith
      exact ⟨⟨t.1, h1.trans t.2.1, h1.trans t.2.2.1, h1.trans t.2.2.2⟩, rfl⟩)
    {0} isCompact_singleton isConnected_singleton
  -- the subspaces `0` and `ℓ²`
  have hbot : (e kbot : Submodule ℂ ell2) = ⊥ := by
    have h1 : (⊥ : Submodule ℂ ell2) ∈ Lat T := ⟨isClosed_singleton, fun x hx => by
      rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
      exact Submodule.zero_mem _⟩
    obtain ⟨x, hx⟩ := e.surjective ⟨⊥, h1⟩
    have h2 : (e kbot : Submodule ℂ ell2) ≤ e x := e.monotone (kbot_le x)
    rw [hx] at h2
    exact le_bot_iff.1 h2
  have htop : (e ktop : Submodule ℂ ell2) = ⊤ := by
    have h1 : (⊤ : Submodule ℂ ell2) ∈ Lat T := ⟨isClosed_univ, fun _ _ => trivial⟩
    obtain ⟨x, hx⟩ := e.surjective ⟨⊤, h1⟩
    have h2 : (e x : Submodule ℂ ell2) ≤ e ktop := e.monotone (le_ktop x)
    rw [hx] at h2
    exact top_le_iff.1 h2
  have hinj : ∀ {x y : KX Z}, (e x : Submodule ℂ ell2) = e y → x = y := fun h => e.injective (Subtype.ext h)
  have hnt : ∀ z, (e (kin z) : Submodule ℂ ell2) ∈ ntLat T := fun z =>
    ⟨(e (kin z)).2, fun h => kin_ne_kbot z (hinj (h.trans hbot.symm)), fun h =>
      kin_ne_ktop z (hinj (h.trans htop.symm))⟩
  have hex : ∀ M ∈ ntLat T, ∃ z, (e (kin z) : Submodule ℂ ell2) = M := fun M hM => by
    obtain ⟨x, hx⟩ := e.surjective ⟨M, hM.1⟩
    have hx' : (e x : Submodule ℂ ell2) = M := congrArg Subtype.val hx
    rcases kx_cases x with rfl | rfl | ⟨z, rfl⟩
    · exact absurd (hx'.symm.trans hbot) hM.2.1
    · exact absurd (hx'.symm.trans htop) hM.2.2
    · exact ⟨z, hx'⟩
  have hinf : ¬ FiniteDimensional ℂ ell2 := fun h => by
    refine hgap kbot (kin a) (lt_of_le_of_ne (kbot_le _) (kin_ne_kbot a).symm) ?_
    exact inferInstance
  -- three subspaces
  have hthree : ∀ M₁ ∈ ntLat T, ∀ M₂ ∈ ntLat T, ∀ M₃ ∈ ntLat T, M₁ ≠ M₂ → M₁ ≠ M₃ → M₂ ≠ M₃ →
      algL {M₁, M₂, M₃} = polyWOT T := by
    intro M₁ m1 M₂ m2 M₃ m3 n1 n2 n3
    obtain ⟨z₁, rfl⟩ := hex M₁ m1
    obtain ⟨z₂, rfl⟩ := hex M₂ m2
    obtain ⟨z₃, rfl⟩ := hex M₃ m3
    have d1 : 0 < dist z₁ z₂ := dist_pos.2 fun h => n1 (by rw [h])
    have d2 : 0 < dist z₁ z₃ := dist_pos.2 fun h => n2 (by rw [h])
    have d3 : 0 < dist z₂ z₃ := dist_pos.2 fun h => n3 (by rw [h])
    have h1 : Filter.Tendsto (fun n : ℕ => r / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
      rw [mul_zero] at h2
      exact h2.congr fun n => mul_one_div _ _
    obtain ⟨n, ⟨h2, h3⟩, h4⟩ := (((h1.eventually_le_const d1).and (h1.eventually_le_const d2)).and
      (h1.eventually_le_const d3)).exists
    rw [← halg n ⟨(z₁, z₂, z₃), h2, h3, h4⟩]
    refine Set.Subset.antisymm (fun B hB x hx => ?_) fun B hB M hM => ?_
    · rcases hx with rfl | rfl | rfl
      · exact hB _ (Or.inl rfl)
      · exact hB _ (Or.inr (Or.inl rfl))
      · exact hB _ (Or.inr (Or.inr rfl))
    · rcases hM with rfl | rfl | rfl
      · exact hB _ (Or.inl rfl)
      · exact hB _ (Or.inr (Or.inl rfl))
      · exact hB _ (Or.inr (Or.inr rfl))
  have hdiag := diagOf_polyWOT hred
  have hrefl : ReflexiveAlg (polyWOT T) := by
    unfold ReflexiveAlg
    rw [latOf_polyWOT]
    refine Set.Subset.antisymm (fun B hB => ?_) (polyWOT_subset ell2 T)
    rw [← hthree _ (hnt a) _ (hnt b) _ (hnt c) (fun h => hab (Sum.inl.inj (hinj h)))
      (fun h => hac (Sum.inl.inj (hinj h))) fun h => hbc (Sum.inl.inj (hinj h))]
    rintro M (rfl | rfl | rfl)
    · exact hB _ (hnt a).1
    · exact hB _ (hnt b).1
    · exact hB _ (hnt c).1
  refine ⟨T, hT, ⟨fun z => e (kin z), ?_, ?_⟩, fun M hM N hN hMN => ?_,
    kadisonSinger_of hinf hdiag ⟨_, hnt a⟩ hthree hrefl,
    fun A hA B hB => ContinuousLinearMap.ext fun x => comm_polyWOT (comm_of_mem_polyWOT hA) hB x, hdiag, hthree,
    fun M₁ m1 M₂ m2 => algL_pair_ne hinf hdiag m1 m2⟩
  · let _ := strongLat T
    exact he.isEmbedding.comp isEmbedding_kin
  · refine Set.Subset.antisymm ?_ fun M hM => hex M hM
    rintro _ ⟨z, rfl⟩
    exact hnt z
  · obtain ⟨z, rfl⟩ := hex M hM
    obtain ⟨w, rfl⟩ := hex N hN
    rw [kin_le_kin (e.le_iff_le.1 hMN)]

end FinInv.CompLat
