import FinInv.ContLatSpaces

/-!
# The subspaces `HF f` form a lattice isomorphic to `L`

The notation is that of `FinInv/ContLatSpaces.lean`. The sequence `en` runs through all nonzero elements of the basis
`B`.

* `mem_HF_of_near`: a vector that is close to the sums of the blocks with `low i ≤ f` after infinitely many splitting
  steps is in `HF f`.
* `HF_le_iff`, `not_finiteDimensional_HF`: `HF f ≤ HF g` if and only if `f ≤ g`, and `HF g ⊖ HF f` is
  infinite-dimensional for `f < g`.
* `HF_sSup_le`: `HF (sup M)` is contained in every closed subspace that contains the `HF f`, `f ∈ M`.
* `mem_HF_sInf`: the intersection of the `HF f`, `f ∈ M`, is contained in `HF (inf M)`.
* `late`: let `f₀` be the infimum of all `f` with `v ∈ HF f`, and `a ≪ f₀`. At all late levels the distance of `v` from
  the sum of the blocks with `low i ≤ f` is at least a fixed positive number, for all `f` with `a ≪̸ f`.

These are Lemma 6.1, Proposition 6.2 and Lemma 6.3 of T. S. Tomar, "Continuous lattices of invariant subspaces",
version 2.
-/

set_option linter.unusedSectionVars false

namespace FinInv.ContLat

open Polynomial Filter Topology FinInv.Base0 FinInv.Q81 ISP ISP.Base41

universe u

variable {L : Type u} [CompleteLattice L] {Sig : Set ℂ} {en : ℕ → L} {ζ : ℕ → ℂ}
  {𝒮 : Sched Sig en ζ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (e : Emb 𝒮.tow H)

/-! ### Splitting steps -/

theorem inv_sqrt_two_lt : (√2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num)

/-- A vector `w ⊥ N` whose distance from `N` is at most `2^{-1/2} ‖w‖` is `0`. -/
theorem eq_zero_of_half {N : Submodule ℂ H} {w : H} (hw : w ∈ Nᗮ)
    (h : ∀ ε > 0, ∃ x ∈ N, ‖w - x‖ ≤ (√2)⁻¹ * ‖w‖ + ε) : w = 0 := by
  by_contra hne
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 hne
  have h1 := inv_sqrt_two_lt
  obtain ⟨x, hx, h2⟩ := h ((1 - (√2)⁻¹) * ‖w‖ / 2) (by have := sub_pos.2 h1; positivity)
  have h3 : ‖w‖ ^ 2 ≤ ‖w‖ * ‖w - x‖ := by
    have h4 : inner ℂ w (w - x) = inner ℂ w w := by
      rw [inner_sub_right, Submodule.inner_left_of_mem_orthogonal hx hw, sub_zero]
    have h5 := norm_inner_le_norm (𝕜 := ℂ) w (w - x)
    rwa [h4, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h5
  have h4 : ‖w‖ ≤ ‖w - x‖ := by nlinarith
  nlinarith

/-- `split_half` along infinitely many splitting steps. -/
theorem half_of_seq {N : Submodule ℂ H} {v : H}
    (h : ∀ ε > 0, ∀ N₀, ∃ s ≥ N₀, (𝒮.st s).ph = Phase.split ∧ ∃ P' : (𝒮.tow.lev (s + 1)).I → Prop,
      (∀ i j, P' ((𝒮.tow.K s).inc i) → WayBelow ((𝒮.tow.lev (s + 1)).lab j) ((𝒮.tow.lev s).lab i) →
        (𝒮.tow.lev (s + 1)).lab j ≤ (𝒮.tow.lev (s + 1)).low ((𝒮.tow.K s).inc i) →
          ∀ x, (𝒮.tow.lev (s + 1)).lv.lev.pr j x = x → e.ι (s + 1) x ∈ N) ∧
      ∃ z ∈ bl (𝒮.tow.lev (s + 1)).lv.lev P', ‖e.ι (s + 1) z - v‖ < ε) :
    ∀ ε > 0, ∃ x ∈ N, ‖v - x‖ ≤ (√2)⁻¹ * ‖v‖ + ε := by
  intro ε hε
  have hδ : 0 < min 1 (ε / 4) := lt_min one_pos (by linarith)
  set δ := min 1 (ε / 4) with hδ'
  have t1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (‖v‖ + 2)) atTop (𝓝 (0 * (‖v‖ + 2))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  rw [zero_mul] at t1
  have t2 := ((e.tendsto_P v).sub_const v).norm
  rw [sub_self, norm_zero] at t2
  obtain ⟨n₀, hn₀⟩ := ((t1.eventually_lt_const hδ).and (t2.eventually_lt_const hδ)).exists_forall_of_atTop
  obtain ⟨s, hs, h1, P', h2, z, hz, h3⟩ := h δ hδ n₀
  obtain ⟨x, hx, h4⟩ := split_half e h1 h2 hz v
  obtain ⟨h5, h6⟩ := hn₀ s hs
  refine ⟨x, hx, h4.trans ?_⟩
  have h7 : ‖e.ι (s + 1) z - e.ι s (e.P s v)‖ ≤ 2 * δ := by
    have e1 : e.ι (s + 1) z - e.ι s (e.P s v) = (e.ι (s + 1) z - v) - (e.ι s (e.P s v) - v) := by abel
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have h8 : ‖v - e.ι s (e.P s v)‖ < δ := by rwa [norm_sub_rev]
  have h9 : δ ≤ 1 := min_le_left _ _
  have h10 : δ ≤ ε / 4 := min_le_right _ _
  have h11 : (1 / 2 : ℝ) ^ s * (‖v‖ + ‖e.ι (s + 1) z - e.ι s (e.P s v)‖) ≤ (1 / 2) ^ s * (‖v‖ + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem mem_HF_of_near {f : L} {v : H} (h : Near e f v) : v ∈ HF e f := by
  have : CompleteSpace (HF e f) := (isClosed_HF e f).completeSpace_coe
  obtain ⟨v', hv', w, hw, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := HF e f) v
  have h1 : Near e f w := by
    have h2 := h.sub e hv'
    rwa [add_sub_cancel_left] at h2
  have h2 : w = 0 := by
    refine eq_zero_of_half hw (half_of_seq e fun ε hε N₀ => ?_)
    obtain ⟨s, hs, h3, z, hz, h4⟩ := h1 ε hε N₀
    exact ⟨s, hs, h3, _, fun i j hi _ hj x hx => ι_block_mem e (hj.trans hi) hx, z, hz, h4⟩
  rw [h2, add_zero]
  exact hv'

/-! ### Labels and lower bounds -/

theorem low_incl {n m : ℕ} (h : n ≤ m) (i : (𝒮.tow.lev n).I) :
    (𝒮.tow.lev n).low i ≤ (𝒮.tow.lev m).low (𝒮.tow.incl n m h i) := by
  induction m, h using Nat.le_induction with
  | base => rw [𝒮.tow.incl_self]
  | succ m h ih =>
    rw [𝒮.tow.incl_succ n m h]
    exact ih.trans ((𝒮.tow.step m).low_inc _)

theorem Sched.split_at {s : ℕ} (hs : (𝒮.st s).ph = Phase.split) :
    (∃ j, (𝒮.tow.lev (s + 1)).lab j = en (𝒮.st s).c) ∧ ∀ i, ∀ c < s, WayBelow (en c) ((𝒮.tow.lev s).lab i) →
      en c ≤ (𝒮.tow.lev (s + 1)).low ((𝒮.tow.K s).inc i) := by
  classical
  have ht := 𝒮.trans s
  unfold Trans at ht
  rw [hs] at ht
  obtain ⟨⟨-, -, h1, h2⟩, -⟩ := ht
  exact ⟨h1, fun i c hc h => h2 i _ (Finset.mem_image.2 ⟨c, Finset.mem_range.2 hc, rfl⟩) h⟩

/-- Every `en c` is the label of a block at all late levels. -/
theorem exists_label (𝒮 : Sched Sig en ζ) (c : ℕ) : ∃ n₀, ∀ n ≥ n₀, ∃ i, (𝒮.tow.lev n).lab i = en c := by
  obtain ⟨s, -, h1, h2⟩ := 𝒮.exists_cycle c
  obtain ⟨⟨j, hj⟩, -⟩ := 𝒮.split_at h1
  exact ⟨s + 1, fun n hn => ⟨𝒮.tow.incl (s + 1) n hn j, by rw [𝒮.tow.lab_incl, hj, h2]⟩⟩

/-- If `en c' ≪ en c`, there is at all late levels a block with label `en c` and lower bound at least `en c'`. -/
theorem exists_label_low (𝒮 : Sched Sig en ζ) {c c' : ℕ} (h : WayBelow (en c') (en c)) :
    ∃ n₀, ∀ n ≥ n₀, ∃ i, (𝒮.tow.lev n).lab i = en c ∧ en c' ≤ (𝒮.tow.lev n).low i := by
  obtain ⟨n₁, hn₁⟩ := exists_label 𝒮 c
  obtain ⟨s, h1, h2, -⟩ := 𝒮.exists_cycle (max n₁ (c' + 1))
  obtain ⟨i, hi⟩ := hn₁ s ((le_max_left _ _).trans h1)
  have h3 := (𝒮.split_at h2).2 i c' ((le_max_right n₁ (c' + 1)).trans h1) (by rwa [hi])
  refine ⟨s + 1, fun n hn => ⟨𝒮.tow.incl (s + 1) n hn ((𝒮.tow.K s).inc i), ?_, h3.trans (low_incl hn _)⟩⟩
  rw [𝒮.tow.lab_incl, (𝒮.tow.step s).lab_inc, hi]

/-! ### The order and the gaps -/

/-- A block whose lower bound is not `≤ f` intersects `HF f` in `0`. -/
theorem eq_zero_of_mem {f : L} {n : ℕ} (hn : 1 ≤ n) {i : (𝒮.tow.lev n).I} (hi : ¬ (𝒮.tow.lev n).low i ≤ f)
    {x : (𝒮.tow.lev n).lv.E} (hx : (𝒮.tow.lev n).lv.lev.pr i x = x) (hxf : e.ι n x ∈ HF e f) : x = 0 := by
  obtain ⟨a, ha, h1⟩ := exists_lo_of_mem e hxf n
  rw [e.P_ι, (e.ι n).norm_map] at h1
  have h2 : (𝒮.tow.lev n).lv.lev.pr i (x - a) = x := by rw [map_sub, hx, ha i hi, sub_zero]
  have h3 : ‖x‖ ≤ (1 / 2) ^ n * ‖x‖ := by
    calc ‖x‖ = ‖(𝒮.tow.lev n).lv.lev.pr i (x - a)‖ := by rw [h2]
      _ ≤ ‖(𝒮.tow.lev n).lv.lev.pr i‖ * (𝒮.eps n * ‖x‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      _ ≤ (𝒮.tow.lev n).kap * (𝒮.eps n * ‖x‖) := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun j => ‖(𝒮.tow.lev n).lv.lev.pr j‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_univ i)) (mul_nonneg (𝒮.eps_nonneg n) (norm_nonneg _))
      _ = (𝒮.tow.lev n).kap * 𝒮.eps n * ‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (𝒮.kap_eps n) (norm_nonneg _)
  have h4 : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ = 1 / 2 := pow_one _
  refine norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))
  nlinarith [norm_nonneg x]

/-- If a block of dimension `d` is mapped into `N'` and intersects `N` in `0`, then `N' ⊖ N` has dimension at least
`d`. -/
theorem dim_le_of_block {I : Type} [Fintype I] [DecidableEq I] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : I → E} {d : ℕ} (h : IsLevel S v d) (i : I)
    (ι : E →ₗᵢ[ℂ] H) {N N' : Submodule ℂ H} (hN : IsClosed (N : Set H)) (hle : N ≤ N')
    (h1 : ∀ x, h.pr i x = x → ι x ∈ N') (h2 : ∀ x, h.pr i x = x → ι x ∈ N → x = 0)
    [FiniteDimensional ℂ ↥(N' ⊓ Nᗮ)] : d ≤ Module.finrank ℂ ↥(N' ⊓ Nᗮ) := by
  have : CompleteSpace N := hN.completeSpace_coe
  let g : E →ₗ[ℂ] H := (Nᗮ.starProjection : H →ₗ[ℂ] H) ∘ₗ ι.toLinearMap
  have hf0 : ∀ x, g x = 0 → ι x ∈ N := fun x hx => by
    have h3 : ι x ∈ Nᗮᗮ := (Submodule.starProjection_apply_eq_zero_iff _).1 hx
    rwa [Submodule.orthogonal_orthogonal] at h3
  have hsub : ∀ l : ℕ, h.pr i ((S ^ l) (v i)) = (S ^ l) (v i) := fun l => by rw [h.pr_pow, ite_eq_left rfl]
  have hli : LinearIndependent ℂ fun l : Fin d => (S ^ (l : ℕ)) (v i) :=
    h.li.comp (fun l : Fin d => (i, l)) fun _ _ h => (Prod.ext_iff.1 h).2
  have hfli : LinearIndependent ℂ (g ∘ fun l : Fin d => (S ^ (l : ℕ)) (v i)) := by
    refine hli.map ?_
    rw [Submodule.disjoint_def]
    intro x hx hx0
    have h3 : Submodule.span ℂ (Set.range fun l : Fin d => (S ^ (l : ℕ)) (v i)) ≤
        LinearMap.ker ((h.pr i : E →ₗ[ℂ] E) - LinearMap.id) := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact sub_eq_zero.2 (hsub l)
    exact h2 x (sub_eq_zero.1 (h3 hx)) (hf0 x hx0)
  have hmem : ∀ l : Fin d, g ((S ^ (l : ℕ)) (v i)) ∈ N' ⊓ Nᗮ := fun l => by
    have h3 : ι ((S ^ (l : ℕ)) (v i)) - g ((S ^ (l : ℕ)) (v i)) ∈ Nᗮᗮ := Submodule.sub_starProjection_mem_orthogonal _
    rw [Submodule.orthogonal_orthogonal] at h3
    have h4 := N'.sub_mem (h1 _ (hsub l)) (hle h3)
    rw [sub_sub_cancel] at h4
    exact ⟨h4, Submodule.starProjection_apply_mem _ _⟩
  have hG : LinearIndependent ℂ fun l : Fin d => (⟨g ((S ^ (l : ℕ)) (v i)), hmem l⟩ : ↥(N' ⊓ Nᗮ)) :=
    LinearIndependent.of_comp (N' ⊓ Nᗮ).subtype hfli
  have h5 := hG.fintype_card_le_finrank
  rwa [Fintype.card_fin] at h5

/-- Every block contains a nonzero vector. -/
theorem exists_ne_zero_block {I : Type} [Fintype I] [DecidableEq I] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : I → E} {d : ℕ} (h : IsLevel S v d) (i : I) :
    ∃ x, h.pr i x = x ∧ x ≠ 0 :=
  ⟨v i, by rw [h.pr_v, ite_eq_left rfl], by simpa using h.li.ne_zero (i, ⟨0, h.pos⟩)⟩

section Basis

variable {B : Set L} (hB : IsWayBelowBasis B) (hen : ∀ b ∈ B, b ≠ ⊥ → ∃ c, en c = b)
include hB hen

/-- If `f ≰ g`, there is at all late levels a block with label `≤ f` whose lower bound is not `≤ g`. -/
theorem exists_block_of_not_le (𝒮 : Sched Sig en ζ) {f g : L} (h : ¬ f ≤ g) :
    ∃ n₀, ∀ n ≥ n₀, ∃ i, (𝒮.tow.lev n).lab i ≤ f ∧ ¬ (𝒮.tow.lev n).low i ≤ g := by
  obtain ⟨b, hb, hb1, hb2⟩ : ∃ b ∈ B, WayBelow b f ∧ ¬ b ≤ g := by
    by_contra hcon
    push Not at hcon
    exact h ((hB f).2.2.2 fun b hb => hcon b hb.1 hb.2)
  obtain ⟨a, ha, ha1, ha2⟩ : ∃ a ∈ B, WayBelow a b ∧ ¬ a ≤ g := by
    by_contra hcon
    push Not at hcon
    exact hb2 ((hB b).2.2.2 fun a ha => hcon a ha.1 ha.2)
  obtain ⟨c, rfl⟩ := hen b hb fun h => hb2 (h ▸ bot_le)
  obtain ⟨c', rfl⟩ := hen a ha fun h => ha2 (h ▸ bot_le)
  obtain ⟨n₀, hn₀⟩ := exists_label_low 𝒮 ha1
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨i, hi1, hi2⟩ := hn₀ n hn
  exact ⟨i, by rw [hi1]; exact hb1.le, fun h1 => ha2 (hi2.trans h1)⟩

theorem not_finiteDimensional_of_not_le {f g : L} (h : ¬ f ≤ g) (hgf : g ≤ f) :
    ¬ FiniteDimensional ℂ ↥(HF e f ⊓ (HF e g)ᗮ) := by
  intro hf
  obtain ⟨n₀, hn₀⟩ := exists_block_of_not_le hB hen 𝒮 h
  obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n, 1 ≤ n ∧ n₀ ≤ n ∧ Module.finrank ℂ ↥(HF e f ⊓ (HF e g)ᗮ) ≤ n :=
    ⟨1 + n₀ + Module.finrank ℂ ↥(HF e f ⊓ (HF e g)ᗮ), by omega, by omega, by omega⟩
  obtain ⟨i, hi1, hi2⟩ := hn₀ n hn2
  have h1 : (𝒮.tow.lev n).lv.d ≤ Module.finrank ℂ ↥(HF e f ⊓ (HF e g)ᗮ) :=
    dim_le_of_block (𝒮.tow.lev n).lv.lev i (e.ι n) (isClosed_HF e g) (HF_mono e hgf)
      (fun _ hx => ι_block_mem e hi1 hx) fun _ hx hxg => eq_zero_of_mem e hn1 hi2 hx hxg
  have h2 := 𝒮.tow.lt_dim n
  omega

theorem le_of_HF_le {f g : L} (h : HF e f ≤ HF e g) : f ≤ g := by
  by_contra hfg
  obtain ⟨n₀, hn₀⟩ := exists_block_of_not_le hB hen 𝒮 hfg
  obtain ⟨n, hn1, hn2⟩ : ∃ n, 1 ≤ n ∧ n₀ ≤ n := ⟨1 + n₀, by omega, by omega⟩
  obtain ⟨i, hi1, hi2⟩ := hn₀ n hn2
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_block (𝒮.tow.lev n).lv.lev i
  exact hx0 (eq_zero_of_mem e hn1 hi2 hx (h (ι_block_mem e hi1 hx)))

theorem HF_le_iff {f g : L} : HF e f ≤ HF e g ↔ f ≤ g := ⟨le_of_HF_le e hB hen, HF_mono e⟩

theorem not_finiteDimensional_HF {f g : L} (h : f < g) : ¬ FiniteDimensional ℂ ↥(HF e g ⊓ (HF e f)ᗮ) :=
  not_finiteDimensional_of_not_le e hB hen (not_le_of_gt h) h.le

end Basis

/-! ### Suprema -/

/-- `HF h` is contained in every closed subspace that contains all `HF a`, `a ≪ h`. -/
theorem HF_le_of_wayBelow {h : L} {N : Submodule ℂ H} (hNc : IsClosed (N : Set H))
    (hN : ∀ a, WayBelow a h → HF e a ≤ N) : HF e h ≤ N := by
  set K := N ⊓ HF e h with hK
  have hKc : IsClosed (K : Set H) := by
    rw [hK, Submodule.coe_inf]
    exact hNc.inter (isClosed_HF e h)
  have : CompleteSpace K := hKc.completeSpace_coe
  intro v hv
  obtain ⟨v', hv', w, hw, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) v
  have hwh : w ∈ HF e h := by
    have h1 := (HF e h).sub_mem hv hv'.2
    rwa [add_sub_cancel_left] at h1
  have h2 : w = 0 := by
    refine eq_zero_of_half hw (half_of_seq e fun ε hε N₀ => ?_)
    obtain ⟨_, ⟨m, x, hx, rfl⟩, h3⟩ := Metric.mem_closure_iff.1
      (show w ∈ closure (UF e h : Set H) from hwh) ε hε
    obtain ⟨s, h4, h5, -⟩ := 𝒮.exists_cycle (max N₀ m)
    have hms : m ≤ s + 1 := ((le_max_right N₀ m).trans h4).trans (Nat.le_succ s)
    refine ⟨s, (le_max_left _ _).trans h4, h5, fun i => (𝒮.tow.lev (s + 1)).lab i ≤ h, fun i j hi hj _ x hx => ?_,
      𝒮.tow.JJ m (s + 1) hms x, JJ_lb hms hx, ?_⟩
    · have hi' : (𝒮.tow.lev s).lab i ≤ h := by
        have h6 := (𝒮.tow.step s).lab_inc i
        rw [← h6]
        exact hi
      have h7 := hj.mono le_rfl hi'
      exact ⟨hN _ h7 (ι_block_mem e le_rfl hx), ι_block_mem e h7.le hx⟩
    · rw [e.ι_JJ, norm_sub_rev, ← dist_eq_norm]
      exact h3
  rw [h2, add_zero]
  exact hv'.1

theorem rg_le (t : ℕ) : rg t ≤ 1 / ((t : ℝ) + 1) := by
  unfold rg
  have h1 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  refine one_div_le_one_div_of_le (by positivity) ?_
  nlinarith

section Basis2

variable {B : Set L} (hB : IsWayBelowBasis B) (hen : ∀ b ∈ B, b ≠ ⊥ → ∃ c, en c = b)
include hB hen

/-- `HF (sup M)` is contained in every closed subspace that contains the `HF f`, `f ∈ M`. -/
theorem HF_sSup_le {M : Set L} {N : Submodule ℂ H} (hNc : IsClosed (N : Set H)) (hN : ∀ f ∈ M, HF e f ≤ N) :
    HF e (sSup M) ≤ N := by
  classical
  refine HF_le_of_wayBelow e hNc fun a ha => ?_
  -- a finite subset of `M`
  obtain ⟨F, hFM, haF⟩ : ∃ F : Finset L, (∀ f ∈ F, f ∈ M) ∧ WayBelow a (F.sup id) := by
    let D : Set L := {x | ∃ F : Finset L, (∀ f ∈ F, f ∈ M) ∧ x = F.sup id}
    have hD : sSup M ≤ sSup D := sSup_le fun f hf => le_sSup ⟨{f}, fun g hg => by
      rw [Finset.mem_singleton.1 hg]; exact hf, by rw [Finset.sup_singleton, id]⟩
    obtain ⟨_, ⟨F, hF, rfl⟩, h1⟩ := wayBelow_sSup hB (D := D) ⟨_, ∅, fun f hf => absurd hf (Finset.notMem_empty f), rfl⟩
      (by
        rintro _ ⟨F, hF, rfl⟩ _ ⟨F', hF', rfl⟩
        exact ⟨_, ⟨F ∪ F', fun f hf => (Finset.mem_union.1 hf).elim (hF f) (hF' f), rfl⟩,
          Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩) (ha.mono le_rfl hD)
    exact ⟨F, hF, h1⟩
  obtain ⟨g, hg1, hg2⟩ := wayBelow_finset_sup hB F id haF
  -- a level from which on all nonzero `g f` are labels
  have hlab : ∃ n₁, ∀ n ≥ n₁, ∀ f ∈ F, g f ≠ ⊥ → ∃ i, (𝒮.tow.lev n).lab i = g f := by
    have h1 : ∀ f, ∃ n₁, ∀ n ≥ n₁, g f ≠ ⊥ → ∃ i, (𝒮.tow.lev n).lab i = g f := fun f => by
      by_cases hf : g f = ⊥
      · exact ⟨0, fun _ _ h => absurd hf h⟩
      · obtain ⟨c, hc⟩ := hen _ (hg1 f).1 hf
        obtain ⟨n₁, hn₁⟩ := exists_label 𝒮 c
        exact ⟨n₁, fun n hn _ => by rw [← hc]; exact hn₁ n hn⟩
    choose n₁ hn₁ using h1
    exact ⟨F.sup n₁, fun n hn f hf => hn₁ f n ((Finset.le_sup hf).trans hn)⟩
  obtain ⟨n₁, hn₁⟩ := hlab
  intro y hy
  refine HF_induction e (p := fun y => y ∈ N) hNc 0 (fun m _ x hx => ?_) hy
  rw [← (𝒮.tow.lev m).lv.lev.sum_pr_apply x, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : (𝒮.tow.lev m).lab i ≤ a
  swap
  · rw [hx i hi, map_zero]
    exact Submodule.zero_mem _
  set x₁ := (𝒮.tow.lev m).lv.lev.pr i x with hx₁
  have hx₁i : (𝒮.tow.lev m).lv.lev.pr i x₁ = x₁ := (𝒮.tow.lev m).lv.lev.pr_idem i x
  -- `x₁` is close to sums of vectors of `N`
  have key : e.ι m x₁ ∈ closure (N : Set H) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt ((‖x₁‖ + 1) / ε)
    obtain ⟨s, h1, h2, -⟩ := 𝒮.exists_cycle (max (max m n₁) n₂)
    have hs1 : m ≤ s + 1 := by have := (le_max_left m n₁).trans ((le_max_left _ n₂).trans h1); omega
    have hs2 : n₁ ≤ s + 1 := by have := (le_max_right m n₁).trans ((le_max_left _ n₂).trans h1); omega
    have hs3 : n₂ ≤ s := (le_max_right _ n₂).trans h1
    obtain ⟨t, ht, -, -, hrel, -⟩ := 𝒮.cycle h2
    let 𝔏 := 𝒮.tow.lev (s + 1)
    let J : Finset 𝔏.I := Finset.univ.filter fun j => ∃ f ∈ F, 𝔏.lab j = g f
    set i' := 𝒮.tow.incl m (s + 1) hs1 i with hi'
    have hJ : 𝔏.lab i' ≤ J.sup 𝔏.lab := by
      have h3 : 𝔏.lab i' = (𝒮.tow.lev m).lab i := 𝒮.tow.lab_incl m (s + 1) hs1 i
      rw [h3]
      refine hi.trans (hg2.trans (Finset.sup_le fun f hf => ?_))
      by_cases hf0 : g f = ⊥
      · rw [hf0]
        exact bot_le
      · obtain ⟨j, hj⟩ := hn₁ (s + 1) hs2 f hf hf0
        rw [← hj]
        exact Finset.le_sup (f := 𝔏.lab) (Finset.mem_filter.2 ⟨Finset.mem_univ j, f, hf, hj⟩)
    have hJ0 : J.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h3
      rw [h3, Finset.sup_empty] at hJ
      exact 𝔏.lab_ne i' (le_bot_iff.1 hJ)
    obtain ⟨g', h3, h4⟩ := hrel (i', J) ⟨hJ0, hJ⟩ (𝒮.tow.JJ m (s + 1) hs1 x₁) (𝒮.tow.JJ_block m (s + 1) hs1 hx₁i)
    refine ⟨e.ι t (∑ j ∈ J, g' j), ?_, ?_⟩
    · rw [map_sum]
      refine Submodule.sum_mem _ fun j hj => ?_
      obtain ⟨-, f, hf, hjf⟩ := Finset.mem_filter.1 hj
      refine hN f (hFM f hf) (ι_block_mem e ?_ (h3 j hj))
      have h5 : (𝒮.tow.lev t).lab (𝒮.tow.incl (s + 1) t ht j) = 𝔏.lab j := 𝒮.tow.lab_incl (s + 1) t ht j
      rw [h5, hjf]
      exact (hg1 f).2.le
    · rw [dist_eq_norm, ← e.ι_JJ m (s + 1) hs1 x₁, ← e.ι_JJ (s + 1) t ht, ← map_sub, (e.ι t).norm_map]
      refine lt_of_le_of_lt h4 ?_
      rw [(𝒮.tow.JJ m (s + 1) hs1).norm_map]
      have h5 : (n₂ : ℝ) ≤ t := by exact_mod_cast (by omega : n₂ ≤ t)
      have h6 : 0 < (t : ℝ) + 1 := by positivity
      have h7 : (‖x₁‖ + 1) < ε * ((t : ℝ) + 1) := by
        rw [div_lt_iff₀ hε] at hn₂
        nlinarith
      calc rg t * ‖x₁‖ ≤ 1 / ((t : ℝ) + 1) * ‖x₁‖ := mul_le_mul_of_nonneg_right (rg_le t) (norm_nonneg _)
        _ < ε := by
          rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ h6]
          linarith
  rwa [hNc.closure_eq] at key

end Basis2

/-! ### Infima -/

/-- The intersection of the `HF f`, `f ∈ M`, is contained in `HF (inf M)`. -/
theorem mem_HF_sInf {M : Set L} {v : H} (hv : ∀ f ∈ M, v ∈ HF e f) : v ∈ HF e (sInf M) := by
  classical
  refine mem_HF_of_near e (near_of_forall e (c := ‖v‖) fun n => ?_)
  let 𝔏 := 𝒮.tow.lev n
  let A : Finset 𝔏.I := Finset.univ.filter fun i => 𝔏.low i ≤ sInf M
  refine ⟨∑ i ∈ A, 𝔏.lv.lev.pr i (e.P n v), Submodule.sum_mem _ fun i hi =>
    bl_block (P := 𝔏.low_le (sInf M)) (Finset.mem_filter.1 hi).2 (𝔏.lv.lev.pr_idem i _), ?_⟩
  have h1 : e.P n v - ∑ i ∈ A, 𝔏.lv.lev.pr i (e.P n v) = ∑ i ∈ Aᶜ, 𝔏.lv.lev.pr i (e.P n v) := by
    have h2 := Finset.sum_add_sum_compl A fun i => 𝔏.lv.lev.pr i (e.P n v)
    rw [𝔏.lv.lev.sum_pr_apply] at h2
    exact sub_eq_of_eq_add' h2.symm
  rw [h1]
  have h2 : ∀ i ∈ Aᶜ, ‖𝔏.lv.lev.pr i (e.P n v)‖ ≤ ‖𝔏.lv.lev.pr i‖ * (𝒮.eps n * ‖v‖) := fun i hi => by
    have h3 : ¬ 𝔏.low i ≤ sInf M := fun h => (Finset.mem_compl.1 hi) (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
    obtain ⟨f, hf, h4⟩ : ∃ f ∈ M, ¬ 𝔏.low i ≤ f := by
      by_contra hcon
      push Not at hcon
      exact h3 (le_sInf hcon)
    obtain ⟨a, ha, h5⟩ := exists_lo_of_mem e (hv f hf) n
    have h6 : 𝔏.lv.lev.pr i (e.P n v) = 𝔏.lv.lev.pr i (e.P n v - a) := by rw [map_sub, ha i h4, sub_zero]
    rw [h6]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h2).trans ?_)
  rw [← Finset.sum_mul]
  have h3 : ∑ i ∈ Aᶜ, ‖𝔏.lv.lev.pr i‖ ≤ 𝔏.kap :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _
  refine (mul_le_mul_of_nonneg_right h3 (mul_nonneg (𝒮.eps_nonneg n) (norm_nonneg v))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (𝒮.kap_eps n) (norm_nonneg v)

/-- The least `f` with `v ∈ HF f`. -/
def least (v : H) : L := sInf {f | v ∈ HF e f}

theorem mem_HF_least (v : H) : v ∈ HF e (least e v) := mem_HF_sInf e fun _ hf => hf

theorem least_le {f : L} {v : H} (hv : v ∈ HF e f) : least e v ≤ f := sInf_le hv

/-! ### Late levels -/

/-- **Late levels.** For `a ≪ least v` there are `η > 0` and `n₀` such that at all levels `n ≥ n₀` the distance of `v`
from the sum of the blocks with `low i ≤ f` is at least `η`, for all `f` with `a ≪̸ f`. -/
theorem late {B : Set L} (hB : IsWayBelowBasis B) {a : L} {v : H} (ha : WayBelow a (least e v)) :
    ∃ η > 0, ∃ n₀, ∀ n ≥ n₀, ∀ f, ¬ WayBelow a f → ∀ z ∈ lo 𝒮.tow f n, η ≤ ‖e.ι n z - v‖ := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ k : ℕ, ∃ n ≥ k, ∃ f, ¬ WayBelow a f ∧ ∃ z ∈ lo 𝒮.tow f n, ‖e.ι n z - v‖ < 1 / ((k : ℝ) + 1) :=
    fun k => hcon (1 / ((k : ℝ) + 1)) (by positivity) k
  choose n hn f hf z hz hzv using h0
  let 𝒰 : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Filter.hyperfilter_le_cofinite
  have t1 : Tendsto (fun k => e.ι (n k) (z k)) 𝒰 (𝓝 v) := by
    refine Tendsto.mono_left ?_ h𝒰
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hzv k).le) ?_)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  -- the lower limit of the `f k`
  let D : Set L := {x | ∃ A ∈ 𝒰, x = ⨅ k ∈ A, f k}
  have hD : D.Nonempty := ⟨_, Set.univ, Filter.univ_mem, rfl⟩
  have hD' : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨A', hA', rfl⟩
    exact ⟨_, ⟨A ∩ A', Filter.inter_mem hA hA', rfl⟩, biInf_mono Set.inter_subset_left,
      biInf_mono Set.inter_subset_right⟩
  have h1 : v ∈ HF e (sSup D) := by
    refine mem_HF_of_near e (near_of_forall e (c := ‖v‖) fun m => ?_)
    obtain ⟨a', ha', h2⟩ := exists_near_lo e (f := sSup D) (n := m) (v := v)
      (mul_nonneg (𝒮.eps_nonneg m) (norm_nonneg v)) fun u hu => by
        -- the blocks with `low i ≤ f k` have `low i ≤ sSup D`, for almost all `k`
        have h3 : ∀ i : (𝒮.tow.lev m).I, ∀ᶠ k in (𝒰 : Filter ℕ), (𝒮.tow.lev m).low i ≤ f k →
            (𝒮.tow.lev m).low i ≤ sSup D := fun i => by
          by_cases h4 : {k | (𝒮.tow.lev m).low i ≤ f k} ∈ 𝒰
          · have h5 : (𝒮.tow.lev m).low i ≤ ⨅ k ∈ {k | (𝒮.tow.lev m).low i ≤ f k}, f k := le_iInf₂ fun _ hk => hk
            exact Filter.Eventually.of_forall fun k _ => h5.trans (le_sSup ⟨_, h4, rfl⟩)
          · filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 h4] with k hk h5
            exact absurd h5 hk
        have h4 := Filter.eventually_all.2 h3
        have h5 : ∀ᶠ k in (𝒰 : Filter ℕ), ‖inner ℂ (e.ι (n k) (z k)) (e.ι m u)‖ ≤
            𝒮.eps m * ‖e.ι (n k) (z k)‖ * ‖u‖ := by
          filter_upwards [h4, h𝒰 (eventually_ge_atTop m)] with k hk hk'
          have h6 : (𝒮.tow.lev m).Perp (f k) u := fun x hx => hu x (bl_mono (fun i hi => hk i hi) hx)
          have h7 := inner_le e (hk'.trans (hn k)) (hz k) h6
          rwa [← (e.ι (n k)).norm_map (z k)] at h7
        exact le_of_tendsto_of_tendsto (t1.inner tendsto_const_nhds).norm
          ((t1.norm.const_mul _).mul_const _) h5
    exact ⟨a', ha', h2.trans (mul_le_mul_of_nonneg_right (𝒮.eps_le m) (norm_nonneg v))⟩
  obtain ⟨_, ⟨A, hA, rfl⟩, h2⟩ := wayBelow_sSup hB hD hD' (ha.mono le_rfl (least_le e h1))
  obtain ⟨k, hk⟩ := 𝒰.nonempty_of_mem hA
  exact hf k (h2.mono le_rfl (iInf₂_le k hk))

end FinInv.ContLat
