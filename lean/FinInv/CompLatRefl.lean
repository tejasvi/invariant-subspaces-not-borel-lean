import FinInv.SpecCompLatRefl
import FinInv.CompLatMain

/-!
# Operators that are not reflexive

This file proves two of the statements of `FinInv/SpecCompLatRefl.lean`.

* `polyWOT_subset : stmt_polyWOT_subset`: `𝒲(T) ⊆ Alg Lat T`. If `x` belongs to a closed invariant subspace `M` and
  `w` is orthogonal to `M`, then `⟨w, q(T) x⟩ = 0` for all polynomials `q`, and hence `⟨w, B x⟩ = 0` for `B ∈ 𝒲(T)`.
* `comm_of_mem_polyWOT`: the operators in `𝒲(T)` commute with `T`.
* `theorem13b : stmt_theorem13b`: **Theorem 1.3(b)** of T. S. Tomar, "Compact lattices of invariant subspaces", version
  3. Let `p` and `q` be as in the definition of a splitting set. Take vectors `u ≠ 0` in `H_p` and `w ≠ 0` orthogonal to
  `H_q`. The operator `K x = ⟨w, x⟩ u` leaves all `H_a`, `a ∈ X`, invariant. If it belonged to `𝒲(T)`, it would commute
  with `T`, and `ℂ u` would be an invariant subspace of dimension `1`. This contradicts the condition on the dimensions.
  According to the paper, this is the proof of W. Yuan and Z. Ren.
* `splitting_iff`: the definition of a splitting set with `⊥ < p` and `q < ⊤`.
-/

namespace FinInv.CompLat

open ISP Polynomial

universe u v

/-- For a set with a least and a greatest element the conditions on `p` and `q` are `⊥ < p` and `q < ⊤`. -/
theorem splitting_iff {X : Type*} [PartialOrder X] [BoundedOrder X] :
    Splitting X ↔ ∃ p q : X, ⊥ < p ∧ q < ⊤ ∧ ∀ x, p ≤ x ∨ x ≤ q := by
  unfold Splitting
  simp only [isBot_iff_eq_bot, isTop_iff_eq_top, bot_lt_iff_ne_bot, lt_top_iff_ne_top, ne_eq]

/-- `𝒲(T) ⊆ Alg Lat T`. -/
theorem polyWOT_subset : stmt_polyWOT_subset.{v} := by
  intro H _ _ _ T B hB M hM x hx
  refine mem_of_inner hM.1 fun w hw => ?_
  refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (norm_nonneg _))
  obtain ⟨q, hq⟩ := hB {(x, w)} ε hε
  have h1 := hq (x, w) (Finset.mem_singleton_self _)
  have h2 : inner ℂ w (aeval T q x) = 0 := by
    rw [← inner_conj_symm, hw _ (aeval_mem_of_Lat hM hx q), map_zero]
  rw [_root_.sub_apply, inner_sub_right, h2, sub_zero, ← inner_conj_symm, RCLike.norm_conj] at h1
  rwa [zero_add]

open Classical in
/-- The operators in `𝒲(T)` commute with `T`. -/
theorem comm_of_mem_polyWOT {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T B : H →L[ℂ] H} (hB : B ∈ polyWOT T) (x : H) : B (T x) = T (B x) := by
  refine ext_inner_left ℂ fun y => sub_eq_zero.1 (norm_eq_zero.1
    (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (norm_nonneg _)))
  obtain ⟨q, hq⟩ := hB {(T x, y), (x, ContinuousLinearMap.adjoint T y)} (ε / 2) (half_pos hε)
  have h1 := hq (T x, y) (Finset.mem_insert_self _ _)
  have h2 := hq (x, ContinuousLinearMap.adjoint T y) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [_root_.sub_apply, inner_sub_right] at h1 h2
  dsimp only at h1 h2
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left] at h2
  have h3 : aeval T q (T x) = T (aeval T q x) := by
    have h4 : aeval T (q * X) x = aeval T (X * q) x := by rw [mul_comm]
    rwa [ISP.Base41.aeval_mul_apply, ISP.Base41.aeval_mul_apply, aeval_X] at h4
  rw [h3] at h1
  have h4 : inner ℂ y (B (T x)) - inner ℂ y (T (B x)) = (inner ℂ y (B (T x)) - inner ℂ y (T (aeval T q x))) -
      (inner ℂ y (T (B x)) - inner ℂ y (T (aeval T q x))) := by ring
  rw [h4, zero_add]
  exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)

/-- **Theorem 1.3(b).** -/
theorem theorem13b : stmt_theorem13b.{u, v} := by
  intro X _ ⟨p, q, hp, hq, hpq⟩ H _ _ _ T e hgap heq
  have hbot : (⊥ : Submodule ℂ H) ∈ Lat T := ⟨isClosed_singleton, fun x hx => by
    rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
    exact Submodule.zero_mem _⟩
  -- the vectors
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ (e p : Submodule ℂ H), u ≠ 0 := by
    refine (Submodule.ne_bot_iff _).1 fun h => hp fun x => e.le_iff_le.1 ?_
    change (e p : Submodule ℂ H) ≤ e x
    rw [h]
    exact bot_le
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ (e q : Submodule ℂ H)ᗮ, w ≠ 0 := by
    have _ : CompleteSpace (e q : Submodule ℂ H) := (e q).2.1.completeSpace_coe
    refine (Submodule.ne_bot_iff _).1 fun h => hq fun x => e.le_iff_le.1 ?_
    change (e x : Submodule ℂ H) ≤ e q
    rw [Submodule.orthogonal_eq_bot_iff.1 h]
    exact le_top
  obtain ⟨K, hK⟩ : ∃ K : H →L[ℂ] H, ∀ x, K x = inner ℂ w x • u :=
    ⟨(innerSL ℂ w).smulRight u, fun _ => rfl⟩
  -- `K` leaves all spaces invariant
  have h1 : K ∈ algLat T := fun M hM x hx => by
    obtain ⟨m, hm⟩ := e.surjective ⟨M, hM⟩
    have hm' : (e m : Submodule ℂ H) = M := congrArg Subtype.val hm
    rw [hK]
    rcases hpq m with h | h
    · have h2 : (e p : Submodule ℂ H) ≤ M := hm' ▸ e.monotone h
      exact M.smul_mem _ (h2 hu)
    · have h2 : M ≤ (e q : Submodule ℂ H) := hm' ▸ e.monotone h
      rw [(Submodule.mem_orthogonal' _ _).1 hw x (h2 hx), zero_smul]
      exact M.zero_mem
  rw [heq] at h1
  -- `u` is an eigenvector
  have hww : (inner ℂ w w : ℂ) ≠ 0 := inner_self_ne_zero.2 hw0
  have h2 : T u = ((inner ℂ w w)⁻¹ * inner ℂ w (T w)) • u := by
    have h3 := comm_of_mem_polyWOT h1 w
    rw [hK, hK, map_smul] at h3
    rw [mul_smul, h3, inv_smul_smul₀ hww]
  have h3 : Submodule.span ℂ {u} ∈ Lat T := by
    refine ⟨Submodule.closed_of_finiteDimensional _, fun x hx => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [map_smul, h2, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  -- the gap
  obtain ⟨a, ha⟩ := e.surjective ⟨⊥, hbot⟩
  obtain ⟨b, hb⟩ := e.surjective ⟨_, h3⟩
  have ha' : (e a : Submodule ℂ H) = ⊥ := congrArg Subtype.val ha
  have hb' : (e b : Submodule ℂ H) = Submodule.span ℂ {u} := congrArg Subtype.val hb
  refine hgap a b (lt_of_le_of_ne (e.le_iff_le.1 ?_) fun h => hu0 ?_) ?_
  · change (e a : Submodule ℂ H) ≤ e b
    rw [ha']
    exact bot_le
  · have h4 : u ∈ (e b : Submodule ℂ H) := hb' ▸ Submodule.mem_span_singleton_self u
    rw [← h, ha'] at h4
    exact (Submodule.mem_bot ℂ).1 h4
  · rw [hb']
    exact Submodule.finiteDimensional_inf_left _ _

end FinInv.CompLat
