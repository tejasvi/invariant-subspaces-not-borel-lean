import FinInv.ContLatLattice
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Limits of the subspaces `HF g`

The notation is that of `FinInv/ContLatSpaces.lean` and `FinInv/ContLatLattice.lean`. Let `𝒰` be an ultrafilter on a set
`ι`, `g : ι → L` and `f ∈ L`. `LimL 𝒰 g f` says that `a ≤ g i` for almost all `i` if `a ≪ f`, and that `a ≤ f` if
`a ≤ g i` for almost all `i`.

* `exists_weak_limit`: a bounded family of vectors has a weak limit along `𝒰` (Banach–Alaoglu).
* `weak_limit_mem`: the weak limit of a bounded family `y i ∈ HF (g i)` is in `HF f`. At a level `m` there are only
  finitely many blocks, so for almost all `i` the blocks with `low j ≤ g i` have `low j ≤ f`. A vector `u ∈ E_m` that
  is orthogonal to the blocks with `low j ≤ f` is then almost orthogonal to `y i` by `inner_HF_le`, and in the limit to
  `y`; now `mem_HF_of_near` can be used.
* `tendsto_infDist`: if `LimL 𝒰 g f`, then `dist(x, HF (g i))` converges to `dist(x, HF f)`. The upper bound holds
  because `HF f` is the closed linear span of the `HF a`, `a ≪ f` (`HF_le_of_wayBelow`), the lower bound by
  `weak_limit_mem`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.ContLat

open Filter Topology ISP ISP.Base41

universe u

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*} (𝒰 : Ultrafilter ι) {y : ι → H}

theorem exists_weak_limit [CompleteSpace H] {C : ℝ} (hy : ∀ i, ‖y i‖ ≤ C) :
    ∃ w, ∀ u, Tendsto (fun i => inner ℂ (y i) u) 𝒰 (𝓝 (inner ℂ w u)) := by
  let Φ : ι → WeakDual ℂ H := fun i => StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H (y i))
  have h1 : ∀ i, Φ i ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H) C := fun i => by
    change InnerProductSpace.toDual ℂ H (y i) ∈ Metric.closedBall (0 : StrongDual ℂ H) C
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact hy i
  obtain ⟨φ, -, h2⟩ := isCompact_iff_ultrafilter_le_nhds'.1
    (WeakDual.isCompact_closedBall (𝕜 := ℂ) (0 : StrongDual ℂ H) C) (𝒰.map Φ)
    (Filter.Eventually.of_forall h1 : ∀ᶠ i in (𝒰 : Filter ι), _)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual φ), fun u => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  have h3 : Tendsto Φ 𝒰 (𝓝 φ) := h2
  exact ((WeakDual.eval_continuous u).tendsto φ).comp h3

theorem norm_sub_le_of_weak {x w : H} {r : ℝ} (h : ∀ u, Tendsto (fun i => inner ℂ (y i) u) 𝒰 (𝓝 (inner ℂ w u)))
    (hr : ∀ᶠ i in (𝒰 : Filter ι), ‖x - y i‖ ≤ r) : ‖x - w‖ ≤ r := by
  have h1 : Tendsto (fun i => ‖(inner ℂ (x - y i) (x - w) : ℂ)‖) 𝒰 (𝓝 ‖(inner ℂ (x - w) (x - w) : ℂ)‖) := by
    simp only [inner_sub_left x]
    exact (tendsto_const_nhds.sub (h (x - w))).norm
  have h2 : ‖(inner ℂ (x - w) (x - w) : ℂ)‖ ≤ r * ‖x - w‖ := by
    refine le_of_tendsto h1 ?_
    filter_upwards [hr] with i hi
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h2
  obtain ⟨i, hi⟩ := hr.exists
  have h3 : 0 ≤ r := (norm_nonneg _).trans hi
  rcases eq_or_lt_of_le (norm_nonneg (x - w)) with h4 | h4
  · rw [← h4]
    exact h3
  · nlinarith

end Hilbert

section Limits

variable {L : Type u} [CompleteLattice L] {ι : Type*}

/-- `g i` converges to `f` along `𝒰`, expressed by the order. -/
def LimL (𝒰 : Ultrafilter ι) (g : ι → L) (f : L) : Prop :=
  (∀ a, WayBelow a f → ∀ᶠ i in (𝒰 : Filter ι), a ≤ g i) ∧ ∀ a, (∀ᶠ i in (𝒰 : Filter ι), a ≤ g i) → a ≤ f

variable {Sig : Set ℂ} {en : ℕ → L} {ζ : ℕ → ℂ} {𝒮 : Sched Sig en ζ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emb 𝒮.tow H) {𝒰 : Ultrafilter ι} {g : ι → L} {f : L}

/-- The weak limit of a bounded family `y i ∈ HF (g i)` is in `HF f`. -/
theorem weak_limit_mem (hf : ∀ a, (∀ᶠ i in (𝒰 : Filter ι), a ≤ g i) → a ≤ f) {y : ι → H} {C : ℝ}
    (hC : ∀ i, ‖y i‖ ≤ C) (hy : ∀ i, y i ∈ HF e (g i)) {w : H}
    (hw : ∀ u, Tendsto (fun i => inner ℂ (y i) u) 𝒰 (𝓝 (inner ℂ w u))) : w ∈ HF e f := by
  obtain ⟨i₀, -⟩ := 𝒰.nonempty_of_mem Filter.univ_mem
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC i₀)
  refine mem_HF_of_near e (near_of_forall e (c := C) fun m => ?_)
  obtain ⟨a, ha, h1⟩ := exists_near_lo e (f := f) (n := m) (v := w) (mul_nonneg (𝒮.eps_nonneg m) hC0) fun u hu => by
    have h2 : ∀ j : (𝒮.tow.lev m).I, ∀ᶠ i in (𝒰 : Filter ι), (𝒮.tow.lev m).low j ≤ g i → (𝒮.tow.lev m).low j ≤ f :=
      fun j => by
        by_cases h3 : ∀ᶠ i in (𝒰 : Filter ι), (𝒮.tow.lev m).low j ≤ g i
        · exact Filter.Eventually.of_forall fun _ _ => hf _ h3
        · filter_upwards [Ultrafilter.eventually_not.2 h3] with i hi h4
          exact absurd h4 hi
    refine le_of_tendsto (hw (e.ι m u)).norm ?_
    filter_upwards [Filter.eventually_all.2 h2] with i hi
    have h4 : (𝒮.tow.lev m).Perp (g i) u := fun x hx => hu x (bl_mono (fun j hj => hi j hj) hx)
    refine (inner_HF_le e (hy i) h4).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC i) (𝒮.eps_nonneg m)) (norm_nonneg u)
  exact ⟨a, ha, h1.trans (mul_le_mul_of_nonneg_right (𝒮.eps_le m) hC0)⟩

/-- The vectors that are limits of vectors of the `HF (g i)`. -/
def limInf (e : Emb 𝒮.tow H) (𝒰 : Ultrafilter ι) (g : ι → L) : Submodule ℂ H where
  carrier := {z | ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), ∃ z' ∈ HF e (g i), ‖z - z'‖ < δ}
  zero_mem' := fun δ hδ => Filter.Eventually.of_forall fun i => ⟨0, Submodule.zero_mem _, by rwa [sub_zero, norm_zero]⟩
  add_mem' := by
    intro z₁ z₂ h1 h2 δ hδ
    filter_upwards [h1 (δ / 2) (half_pos hδ), h2 (δ / 2) (half_pos hδ)] with i ⟨x₁, hx₁, h3⟩ ⟨x₂, hx₂, h4⟩
    refine ⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂, ?_⟩
    rw [add_sub_add_comm]
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  smul_mem' := by
    intro c z h δ hδ
    have hc : 0 < ‖c‖ + 1 := by positivity
    filter_upwards [h (δ / (‖c‖ + 1)) (div_pos hδ hc)] with i ⟨x, hx, h3⟩
    refine ⟨c • x, Submodule.smul_mem _ c hx, ?_⟩
    rw [← smul_sub, norm_smul]
    rw [lt_div_iff₀ hc] at h3
    nlinarith [norm_nonneg (z - x)]

theorem isClosed_limInf : IsClosed (limInf e 𝒰 g : Set H) := by
  refine isClosed_of_closure_subset fun z hz δ hδ => ?_
  obtain ⟨z₁, h1, h2⟩ := Metric.mem_closure_iff.1 hz (δ / 2) (half_pos hδ)
  rw [dist_eq_norm] at h2
  filter_upwards [h1 (δ / 2) (half_pos hδ)] with i ⟨x, hx, h3⟩
  refine ⟨x, hx, ?_⟩
  rw [← sub_add_sub_cancel z z₁ x]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

/-- The distances from the subspaces converge. -/
theorem tendsto_infDist (h : LimL 𝒰 g f) (x : H) :
    Tendsto (fun i => Metric.infDist x (HF e (g i) : Set H)) 𝒰 (𝓝 (Metric.infDist x (HF e f : Set H))) := by
  have hne : ∀ f, (HF e f : Set H).Nonempty := fun f => ⟨0, Submodule.zero_mem _⟩
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
  · -- the lower bound
    by_contra hcon
    obtain ⟨r', h1, h2⟩ := _root_.exists_between hr
    have h3 : ∀ i, ∃ y ∈ HF e (g i), ‖y‖ ≤ ‖x‖ + |r'| ∧
        (¬ r < Metric.infDist x (HF e (g i) : Set H) → ‖x - y‖ ≤ r') := fun i => by
      by_cases h4 : r < Metric.infDist x (HF e (g i) : Set H)
      · exact ⟨0, Submodule.zero_mem _, by rw [norm_zero]; positivity, fun h5 => absurd h4 h5⟩
      · obtain ⟨y, hy, h5⟩ := (Metric.infDist_lt_iff (hne _)).1 (lt_of_le_of_lt (not_lt.1 h4) h1)
        rw [dist_eq_norm] at h5
        refine ⟨y, hy, ?_, fun _ => h5.le⟩
        have h6 := norm_sub_norm_le y x
        rw [norm_sub_rev] at h6
        linarith [le_abs_self r']
    choose y hy hC hyr using h3
    obtain ⟨w, hw⟩ := exists_weak_limit 𝒰 hC
    have h4 : ‖x - w‖ ≤ r' := norm_sub_le_of_weak 𝒰 hw ((Ultrafilter.eventually_not.2 hcon).mono hyr)
    have h5 := Metric.infDist_le_dist_of_mem (x := x) (weak_limit_mem e h.2 hC hy hw)
    rw [dist_eq_norm] at h5
    linarith
  · -- the upper bound
    obtain ⟨z, hz, h1⟩ := (Metric.infDist_lt_iff (hne f)).1 hr
    rw [dist_eq_norm] at h1
    have h2 : HF e f ≤ limInf e 𝒰 g := HF_le_of_wayBelow e (isClosed_limInf e) fun a ha z hz δ hδ => by
      filter_upwards [h.1 a ha] with i hi
      exact ⟨z, HF_mono e hi hz, by rwa [sub_self, norm_zero]⟩
    filter_upwards [h2 hz (r - ‖x - z‖) (sub_pos.2 h1)] with i ⟨z', hz', h3⟩
    refine (Metric.infDist_lt_iff (hne _)).2 ⟨z', hz', ?_⟩
    rw [dist_eq_norm, ← sub_add_sub_cancel x z z']
    exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

end Limits

end FinInv.ContLat
