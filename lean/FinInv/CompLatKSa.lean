import FinInv.SpecCompLatKS
import FinInv.CompLatHull
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Self-adjoint operators that commute with an operator or with two projections

The general part of the proof of Corollary 1.4 of T. S. Tomar, "Compact lattices of invariant subspaces", version 3.

* `algSub`: the set `Alg 𝓛` is an algebra.
* `comm_polyWOT`: an operator that commutes with `T` commutes with all operators in `𝒲(T)`. So `𝒲(T)` is abelian.
* `scalar_of_selfAdjoint`: let `T` have no reducing subspaces except `0` and `H`. Then a self-adjoint operator `S`
  that commutes with `T` is a multiple of `1`. For real `c` let `F` and `G` be the positive and the negative part of
  `S - c`. The kernel of `F` reduces `T`, so it is `0` or `H`; as `F G = 0`, one of the operators `F`, `G` is `0`. So
  the spectrum of `S` lies on one side of every number `c`, and it consists of one point. In the paper this follows
  from the fact that a von Neumann algebra without projections except `0` and `1` consists of the multiples of `1`.
* `diagOf_polyWOT`: hence `𝒲(T) ∩ 𝒲(T)* = ℂ 1`.
* `exists_comm_two`: for two closed subspaces `M`, `N`, `M ≠ 0`, of an infinite-dimensional space there is a
  self-adjoint operator that leaves both invariant and is not a multiple of `1`. Let `P`, `Q` be the projections. The
  operator `(P - Q)²` commutes with both. If it is the number `c`, then `P Q P = (1 - c) P`, and for `0 ≠ v ∈ M` the
  span of `v` and `Q v` is invariant under `P` and `Q`, and one can take the projection onto it. The paper refers to a
  theorem on two projections instead, for which it cites P. R. Halmos.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open ISP Polynomial

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The set `Alg 𝓛` is an algebra. -/
def algSub (𝓛 : Set (Submodule ℂ H)) : Subalgebra ℂ (H →L[ℂ] H) where
  carrier := algL 𝓛
  mul_mem' hA hB := fun M hM x hx => hA M hM _ (hB M hM x hx)
  add_mem' hA hB := fun M hM x hx => M.add_mem (hA M hM x hx) (hB M hM x hx)
  algebraMap_mem' c := fun M _ _ hx => M.smul_mem c hx

theorem coe_algSub (𝓛 : Set (Submodule ℂ H)) : (algSub 𝓛 : Set (H →L[ℂ] H)) = algL 𝓛 := rfl

variable [CompleteSpace H] {T : H →L[ℂ] H}

/-- An operator that commutes with `T` commutes with the operators in `𝒲(T)`. -/
theorem comm_polyWOT {A B : H →L[ℂ] H} (hA : ∀ x, A (T x) = T (A x)) (hB : B ∈ polyWOT T) (x : H) :
    A (B x) = B (A x) := by
  classical
  refine ext_inner_left ℂ fun y => sub_eq_zero.1 (norm_eq_zero.1
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (norm_nonneg _)))
  obtain ⟨q, hq⟩ := hB {(x, ContinuousLinearMap.adjoint A y), (A x, y)} (ε / 2) (half_pos hε)
  have h1 := hq _ (Finset.mem_insert_self _ _)
  have h2 := hq _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [_root_.sub_apply, inner_sub_right] at h1 h2
  dsimp only at h1 h2
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    FinInv.Base0.aeval_intertwine A hA] at h1
  have h4 : inner ℂ y (A (B x)) - inner ℂ y (B (A x)) = (inner ℂ y (A (B x)) - inner ℂ y (aeval T q (A x))) -
      (inner ℂ y (B (A x)) - inner ℂ y (aeval T q (A x))) := by ring
  rw [h4, zero_add]
  exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)

/-! ### Self-adjoint operators that commute with `T` -/

/-- The kernel of a self-adjoint operator that commutes with `T` reduces `T`. -/
theorem ker_reduces {F : H →L[ℂ] H} (hF : IsSelfAdjoint F) (hFT : ∀ x, F (T x) = T (F x)) :
    F.toLinearMap.eqLocus 0 ∈ Lat T ∧ (F.toLinearMap.eqLocus 0)ᗮ ∈ Lat T := by
  have h1 : ∀ x, x ∈ F.toLinearMap.eqLocus 0 ↔ F x = 0 := fun _ => Iff.rfl
  refine ⟨⟨isClosed_eq F.continuous continuous_const, fun x hx => ?_⟩, Submodule.isClosed_orthogonal _, fun y hy => ?_⟩
  · rw [h1] at hx ⊢
    rw [hFT, hx, map_zero]
  · refine (Submodule.mem_orthogonal _ _).2 fun x hx => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left]
    refine (Submodule.mem_orthogonal _ _).1 hy _ ((h1 _).2 (ext_inner_right ℂ fun w => ?_))
    rw [h1] at hx
    have h2 : ∀ u w, inner ℂ (F u) w = inner ℂ u (F w) := fun u w => by
      rw [← ContinuousLinearMap.adjoint_inner_left, hF.adjoint_eq]
    rw [h2, ContinuousLinearMap.adjoint_inner_left, ← hFT, ← h2, hx, inner_zero_left, inner_zero_left]

/-- **Self-adjoint operators that commute with `T`** are multiples of `1`. -/
theorem scalar_of_selfAdjoint (hred : ∀ M : Submodule ℂ H, M ∈ Lat T → Mᗮ ∈ Lat T → M = ⊥ ∨ M = ⊤) {S : H →L[ℂ] H}
    (hS : IsSelfAdjoint S) (hST : ∀ x, S (T x) = T (S x)) : ∃ c : ℝ, S = (c : ℂ) • 1 := by
  have hcomm : Commute S T := ContinuousLinearMap.ext hST
  -- one of the two parts is zero
  have key : ∀ c : ℝ, cfc (fun x : ℝ => max (x - c) 0) S = 0 ∨ cfc (fun x : ℝ => max (c - x) 0) S = 0 := fun c => by
    obtain ⟨F, hF⟩ : ∃ F, F = cfc (fun x : ℝ => max (x - c) 0) S := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = cfc (fun x : ℝ => max (c - x) 0) S := ⟨_, rfl⟩
    have h1 : F * G = 0 := by
      rw [hF, hG, ← cfc_mul (fun x : ℝ => max (x - c) 0) (fun x : ℝ => max (c - x) 0) S (by fun_prop) (by fun_prop)]
      have h2 : (fun x : ℝ => max (x - c) 0 * max (c - x) 0) = fun _ => 0 := funext fun x => by
        rcases le_total x c with h | h
        · rw [max_eq_right (sub_nonpos.2 h), zero_mul]
        · rw [max_eq_right (sub_nonpos.2 h), mul_zero]
      rw [h2, cfc_const (0 : ℝ) S hS, map_zero]
    have h2 : IsSelfAdjoint F := hF ▸ cfc_predicate _ S
    have h3 : ∀ x, F (T x) = T (F x) := fun x => DFunLike.congr_fun (hF ▸ hcomm.cfc_real _ : Commute F T).eq x
    obtain ⟨h4, h5⟩ := ker_reduces h2 h3
    rw [← hF, ← hG]
    rcases hred _ h4 h5 with h6 | h6
    · refine Or.inr (ContinuousLinearMap.ext fun x => ?_)
      have h7 : G x ∈ F.toLinearMap.eqLocus 0 := DFunLike.congr_fun h1 x
      rw [h6] at h7
      exact (Submodule.mem_bot ℂ).1 h7
    · refine Or.inl (ContinuousLinearMap.ext fun x => ?_)
      have h7 : x ∈ F.toLinearMap.eqLocus 0 := h6 ▸ Submodule.mem_top
      exact h7
  -- the spectrum is one point
  have h1 : (spectrum ℝ S).Subsingleton := by
    have h2 : ∀ a ∈ spectrum ℝ S, ∀ b ∈ spectrum ℝ S, ¬ a < b := fun a ha b hb hab => by
      have h0 : cfc (fun _ : ℝ => (0 : ℝ)) S = 0 := by rw [cfc_const (0 : ℝ) S hS, map_zero]
      rcases key ((a + b) / 2) with h3 | h3
      · have h4 := (cfc_eq_cfc_iff_eqOn (hf := by fun_prop) (hg := by fun_prop)).1 (h3.trans h0.symm) hb
        have h5 : b - (a + b) / 2 ≤ 0 := (le_max_left _ _).trans h4.le
        linarith
      · have h4 := (cfc_eq_cfc_iff_eqOn (hf := by fun_prop) (hg := by fun_prop)).1 (h3.trans h0.symm) ha
        have h5 : (a + b) / 2 - a ≤ 0 := (le_max_left _ _).trans h4.le
        linarith
    exact fun a ha b hb => le_antisymm (not_lt.1 (h2 b hb a ha)) (not_lt.1 (h2 a ha b hb))
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x ∈ spectrum ℝ S, x = c := by
    rcases (spectrum ℝ S).eq_empty_or_nonempty with h2 | ⟨c, hc⟩
    · exact ⟨0, fun x hx => absurd hx (h2 ▸ Set.notMem_empty x)⟩
    · exact ⟨c, fun x hx => h1 hx hc⟩
  refine ⟨c, ?_⟩
  have h2 : cfc (fun x : ℝ => x) S = cfc (fun _ : ℝ => c) S := cfc_congr fun x hx => hc x hx
  rw [cfc_id' ℝ S hS, cfc_const c S hS, Algebra.algebraMap_eq_smul_one] at h2
  rw [h2]
  refine ContinuousLinearMap.ext fun x => ?_
  exact (Complex.coe_smul c x).symm

/-- `𝒲(T) ∩ 𝒲(T)* = ℂ 1`. -/
theorem diagOf_polyWOT (hred : ∀ M : Submodule ℂ H, M ∈ Lat T → Mᗮ ∈ Lat T → M = ⊥ ∨ M = ⊤) :
    diagOf (polyWOT T) = Set.range (fun c : ℂ => c • (1 : H →L[ℂ] H)) := by
  refine Set.Subset.antisymm (fun A hA => ?_) ?_
  · have h1 := comm_of_mem_polyWOT hA.1
    have h2 := comm_of_mem_polyWOT hA.2
    -- the real and the imaginary part
    have h3 : IsSelfAdjoint (A + star A) := IsSelfAdjoint.add_star_self A
    have h4 : IsSelfAdjoint (Complex.I • (A - star A)) := by
      rw [isSelfAdjoint_iff, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
        neg_sub]
    obtain ⟨a, ha⟩ := scalar_of_selfAdjoint hred h3 fun x => by
      change A (T x) + ContinuousLinearMap.adjoint A (T x) = T (A x + ContinuousLinearMap.adjoint A x)
      rw [h1, h2, map_add]
    obtain ⟨b, hb⟩ := scalar_of_selfAdjoint hred h4 fun x => by
      change Complex.I • (A (T x) - ContinuousLinearMap.adjoint A (T x)) =
        T (Complex.I • (A x - ContinuousLinearMap.adjoint A x))
      rw [h1, h2, map_smul, map_sub]
    refine ⟨(a - Complex.I * b) / 2, ContinuousLinearMap.ext fun x => ?_⟩
    have h5 : A x + star A x = (a : ℂ) • x := DFunLike.congr_fun ha x
    have h6 : Complex.I • (A x - star A x) = (b : ℂ) • x := DFunLike.congr_fun hb x
    have h7 : A x - star A x = -(Complex.I * b) • x := by
      rw [neg_smul, mul_smul, ← h6, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    change ((a - Complex.I * b) / 2 : ℂ) • x = A x
    have h8 : (2 : ℂ) • A x = (a - Complex.I * b) • x := by
      rw [two_smul, sub_eq_add_neg, add_smul, ← h5, ← h7]
      abel
    rw [div_eq_inv_mul, mul_smul, ← h8, inv_smul_smul₀ two_ne_zero]
  · rintro _ ⟨c, rfl⟩
    have h1 : ∀ c : ℂ, c • (1 : H →L[ℂ] H) ∈ polyWOT T := fun c s ε hε => ⟨C c, fun p _ => by
      rw [aeval_C, Algebra.algebraMap_eq_smul_one, sub_self, _root_.zero_apply, inner_zero_right, norm_zero]
      exact hε⟩
    refine ⟨h1 c, ?_⟩
    have h2 : ContinuousLinearMap.adjoint (c • (1 : H →L[ℂ] H)) = (starRingEnd ℂ c) • 1 := by
      change star (c • (1 : H →L[ℂ] H)) = _
      rw [star_smul, star_one]
      rfl
    rw [h2]
    exact h1 _

/-! ### Two projections -/

/-- A self-adjoint operator that leaves `N` invariant commutes with the projection onto `N`. -/
theorem comm_starProjection {N : Submodule ℂ H} [N.HasOrthogonalProjection] {P : H →L[ℂ] H} (hP : IsSelfAdjoint P)
    (hN : ∀ x ∈ N, P x ∈ N) (x : H) : P (N.starProjection x) = N.starProjection (P x) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hN _ (Submodule.starProjection_apply_mem _ _))
    fun w hw => ?_
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right, hP.adjoint_eq]
  exact Submodule.starProjection_inner_eq_zero x _ (hN w hw)

/-- **Two subspaces.** -/
theorem exists_comm_two (hinf : ¬ FiniteDimensional ℂ H) {M N : Submodule ℂ H} (hM : IsClosed (M : Set H))
    (hN : IsClosed (N : Set H)) (hM0 : M ≠ ⊥) : ∃ R : H →L[ℂ] H, IsSelfAdjoint R ∧ (∀ x ∈ M, R x ∈ M) ∧
      (∀ x ∈ N, R x ∈ N) ∧ ∀ c : ℂ, R ≠ c • 1 := by
  have _ : CompleteSpace M := hM.completeSpace_coe
  have _ : CompleteSpace N := hN.completeSpace_coe
  obtain ⟨P, hP⟩ : ∃ P, P = M.starProjection := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = N.starProjection := ⟨_, rfl⟩
  have hPs : IsSelfAdjoint P := hP ▸ isSelfAdjoint_starProjection M
  have hQs : IsSelfAdjoint Q := hQ ▸ isSelfAdjoint_starProjection N
  have hPi : ∀ x, P (P x) = P x := fun x => by
    rw [hP]
    exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ x)
  have hQi : ∀ x, Q (Q x) = Q x := fun x => by
    rw [hQ]
    exact Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ x)
  have hPm : ∀ x, x ∈ M ↔ P x = x := fun x => hP ▸ (Submodule.starProjection_eq_self_iff (K := M)).symm
  have hQm : ∀ x, x ∈ N ↔ Q x = x := fun x => hQ ▸ (Submodule.starProjection_eq_self_iff (K := N)).symm
  -- an operator that commutes with `P` and `Q` leaves `M` and `N` invariant
  have key : ∀ R : H →L[ℂ] H, IsSelfAdjoint R → (∀ x, R (P x) = P (R x)) → (∀ x, R (Q x) = Q (R x)) →
      (∀ c : ℂ, R ≠ c • 1) → ∃ R : H →L[ℂ] H, IsSelfAdjoint R ∧ (∀ x ∈ M, R x ∈ M) ∧
        (∀ x ∈ N, R x ∈ N) ∧ ∀ c : ℂ, R ≠ c • 1 := fun R h1 h2 h3 h4 =>
    ⟨R, h1, fun x hx => (hPm _).2 (by rw [← h2, (hPm x).1 hx]), fun x hx => (hQm _).2 (by rw [← h3, (hQm x).1 hx]), h4⟩
  by_cases hA : ∃ c : ℂ, (P - Q) * (P - Q) = c • 1
  · obtain ⟨c, hc⟩ := hA
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hM0
    have hPv := (hPm v).1 hv
    have h1 : P (Q v) = (1 - c) • v := by
      have h2 : (P - Q) ((P - Q) v) = c • v := DFunLike.congr_fun hc v
      have h3 : (P - Q) ((P - Q) v) = v - P (Q v) := by
        rw [_root_.sub_apply, _root_.sub_apply, map_sub, map_sub, hPv, hPv, hQi, sub_self, sub_zero]
      rw [h3] at h2
      rw [sub_smul, one_smul, ← h2, sub_sub_cancel]
    obtain ⟨L, hL⟩ : ∃ L : Submodule ℂ H, L = Submodule.span ℂ {v, Q v} := ⟨_, rfl⟩
    have hfin : FiniteDimensional ℂ L := by
      rw [hL]
      exact FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
    have hvL : v ∈ L := hL ▸ Submodule.subset_span (Set.mem_insert _ _)
    have hQvL : Q v ∈ L := hL ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    have hinv : ∀ A : H →L[ℂ] H, A v ∈ L → A (Q v) ∈ L → ∀ x ∈ L, A x ∈ L := fun A h2 h3 x hx => by
      have h4 : L ≤ L.comap A.toLinearMap := by
        nth_rw 1 [hL]
        refine Submodule.span_le.2 ?_
        rintro y (rfl | rfl)
        · exact h2
        · exact h3
      exact h4 hx
    refine key L.starProjection (isSelfAdjoint_starProjection L)
      (fun x => (comm_starProjection hPs (hinv P ?_ ?_) x).symm)
      (fun x => (comm_starProjection hQs (hinv Q ?_ ?_) x).symm) fun a ha => ?_
    · rwa [hPv]
    · rw [h1]
      exact L.smul_mem _ hvL
    · exact hQvL
    · rwa [hQi]
    · -- the projection is not a multiple of `1`
      have h2 : a • v = v := by
        have h3 : L.starProjection v = v := Submodule.starProjection_eq_self_iff.2 hvL
        rw [ha] at h3
        exact h3
      have h3 : a = 1 := by
        have h4 : (a - 1) • v = 0 := by rw [sub_smul, one_smul, h2, sub_self]
        exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right hv0)
      have h4 : L = ⊤ := Submodule.eq_top_iff'.2 fun x => by
        refine Submodule.starProjection_eq_self_iff.1 ?_
        rw [ha, h3, one_smul]
        rfl
      rw [h4] at hfin
      exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := H)))
  · push Not at hA
    refine key ((P - Q) * (P - Q)) ?_ (fun x => ?_) (fun x => ?_) hA
    · have h1 : IsSelfAdjoint (P - Q) := hPs.sub hQs
      rw [isSelfAdjoint_iff, star_mul, h1.star_eq]
    · change (P - Q) ((P - Q) (P x)) = P ((P - Q) ((P - Q) x))
      simp only [_root_.sub_apply, map_sub, hPi, hQi]
      abel
    · change (P - Q) ((P - Q) (Q x)) = Q ((P - Q) ((P - Q) x))
      simp only [_root_.sub_apply, map_sub, hPi, hQi]
      abel

end General

end FinInv.CompLat
