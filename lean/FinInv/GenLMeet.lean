import FinInv.GenLThr
import FinInv.TreeWait

/-!
# Two labels whose copies have the infimum `0` or the supremum `1`

The notation is that of `FinInv/GenRun.lean` and `FinInv/GenLThr.lean`, with `Σ = {0}`. This contains the lemma on
waiting nodes (Lemma 5.4) and the intersections and sums in Proposition 6.2 of T. S. Tomar, "Operators with invariant
subspaces do not form a Borel set". The proof is a dual form of the proof of the paper, as in `FinInv/TreeWait.lean`.

* `TT R n σ a`: the operator `1 - p_a` on `E_n` for `σ = false`, and `p_a` for `σ = true`. `TT_jl`: in a later level
  it acts on the copies of `E_n` almost as the operators for the images of the label.
* `Spl R n σ a a'`: every vector `x ∈ E_n` is a sum `TT a g + TT a' g'` with `‖g‖, ‖g'‖ ≤ K_n ‖x‖`. `spl_inf`: this is
  true for `σ = false` and even `n` if `a ∧ a' = 0`. `spl_sup`: it is true for `σ = true` and odd `n` if `a ∨ a' = 1`.
  In the first case `p_a` is the projection onto the lower space, and in the second case onto the upper space.
* `split_le`: let `a, a' ∈ P_{n+d}` be labels such that this holds for their images under every copy, and let
  `u ∈ E_{n+d}` with `‖TT a u‖, ‖TT a' u‖ ≤ w`. Then the projection of `u` to `E_n` has at most the norm
  `2 K_n (w + 4 λ_n ‖u‖)`. To see this, a vector in `E_n` is written as such a sum, in every copy separately.
* `split_zero`: so a vector `v` is `0` if for all large `n` of one parity there are such labels with arbitrarily small
  `w` for the projections of `v`.
* `inf_zero`, `sup_zero`: for two threads whose labels have the infimum `0` (the supremum `1`) at all late times the
  subspaces have the intersection `0` (and no vector `≠ 0` is orthogonal to both).
-/

set_option linter.unusedSectionVars false

namespace FinInv.TreeL

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Gen FinInv.FinHt Classical Polynomial Filter Topology

variable {R : GT {0}}

/-- The projection of a label or its complement. -/
noncomputable def TT (R : GT {0}) (n : ℕ) (σ : Bool) (a : R.P n) : (R.lv n).E →L[ℂ] (R.lv n).E :=
  if σ then sp R n (sgn n) a else 1 - sp R n (sgn n) a

theorem TT_true (n : ℕ) (a : R.P n) (x : (R.lv n).E) : TT R n true a x = sp R n (sgn n) a x := rfl

theorem TT_false (n : ℕ) (a : R.P n) (x : (R.lv n).E) : TT R n false a x = x - sp R n (sgn n) a x := rfl

theorem inner_TT (n : ℕ) (σ : Bool) (a : R.P n) (x y : (R.lv n).E) :
    inner ℂ (TT R n σ a x) y = (inner ℂ x (TT R n σ a y) : ℂ) := by
  cases σ
  · rw [TT_false, TT_false, inner_sub_left, inner_sub_right, inner_sp]
  · rw [TT_true, TT_true, inner_sp]

theorem TT_jl (n d : ℕ) (σ : Bool) (a : R.P (n + d)) (f : GT.Cp R n d → (R.lv n).E) :
    ‖TT R (n + d) σ a (jl R n d f) - jl R n d fun c => TT R n σ (GT.cm R n d c a) (f c)‖ ≤
      4 * R.lam n * ‖jl R n d f‖ := by
  have h1 := sp_jl (R := R) n d a f
  cases σ
  · have h2 : (jl R n d fun c => TT R n false (GT.cm R n d c a) (f c)) =
        jl R n d f - jl R n d fun c => sp R n (sgn n) (GT.cm R n d c a) (f c) := by
      rw [← map_sub]
      rfl
    rw [h2, TT_false, sub_sub_sub_cancel_left, norm_sub_rev]
    exact h1
  · exact h1

/-- The bound for the blocks. -/
noncomputable def Kn (R : GT {0}) (n : ℕ) : ℝ := 1 + ∑ p, ‖(R.lv n).lev.pr p‖

theorem Kn_pos (n : ℕ) : 0 < Kn R n := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- Every vector is a sum of two vectors in the ranges, with bounds. -/
def Spl (R : GT {0}) (n : ℕ) (σ : Bool) (a a' : R.P n) : Prop :=
  ∀ x : (R.lv n).E, ∃ g g' : (R.lv n).E, ‖g‖ ≤ Kn R n * ‖x‖ ∧ ‖g'‖ ≤ Kn R n * ‖x‖ ∧ x = TT R n σ a g + TT R n σ a' g'

/-- **The infimum `0`.** -/
theorem spl_inf {n : ℕ} (hn : Even n) {a a' : R.P n} (h : a ⊓ a' = ⊥) : Spl R n false a a' := fun x =>
  FinInv.Tree.exists_split hn (fun _ h1 h2 => le_bot_iff.1 ((le_inf h1 h2).trans h.le)) x

/-- **The supremum `1`.** -/
theorem spl_sup {n : ℕ} (hn : ¬ Even n) {a a' : R.P n} (h : a ⊔ a' = ⊤) : Spl R n true a a' := fun x => by
  have hs : sgn n = true := decide_eq_true hn
  let G : Finset (Om (R.P n)) → (R.lv n).E →L[ℂ] (R.lv n).E := fun s => ∑ p ∈ s, (R.lv n).lev.pr p
  have hG : ∀ s, ‖G s x‖ ≤ Kn R n * ‖x‖ := fun s => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun _ _ _ => norm_nonneg _).trans ?_)
    unfold Kn
    linarith
  -- a sum of blocks that belong to the upper space of the label
  have hz : ∀ (s : Finset (Om (R.P n))) (c : R.P n), (∀ p ∈ s, ¬ c ≤ p.1.2) → TT R n true c (G s x) = G s x := by
    intro s c hc
    refine selProj_of_mem _ fun p hp => ?_
    rw [hs] at hp
    change (R.lv n).lev.pr p ((∑ q ∈ s, (R.lv n).lev.pr q) x) = 0
    rw [sum_apply, map_sum]
    refine Finset.sum_eq_zero fun q hq => IsLevel.pr_ne _ ?_ _
    rintro rfl
    exact hp (hc _ hq)
  obtain ⟨s, hsd⟩ : ∃ s : Finset (Om (R.P n)), s = Finset.univ.filter fun p => ¬ a ≤ p.1.2 := ⟨_, rfl⟩
  have h1 : ∀ p ∈ s, ¬ a ≤ p.1.2 := fun p hp => by
    rw [hsd] at hp
    exact (Finset.mem_filter.1 hp).2
  have h2 : ∀ p ∈ sᶜ, ¬ a' ≤ p.1.2 := fun p hp h3 => by
    have h4 : a ≤ p.1.2 := by
      by_contra h5
      refine (Finset.mem_compl.1 hp) ?_
      rw [hsd]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h5⟩
    exact p.2 (le_top.trans (h.ge.trans (sup_le h4 h3)))
  refine ⟨G s x, G sᶜ x, hG _, hG _, ?_⟩
  rw [hz s a h1, hz sᶜ a' h2]
  change x = (∑ p ∈ s, (R.lv n).lev.pr p) x + (∑ p ∈ sᶜ, (R.lv n).lev.pr p) x
  rw [← _root_.add_apply, Finset.sum_add_sum_compl, (R.lv n).lev.sum_pr]
  rfl

/-- One of the two summands. -/
theorem summand_le {n d : ℕ} {σ : Bool} {a : R.P (n + d)} {f : GT.Cp R n d → (R.lv n).E} {u : (R.lv (n + d)).E}
    {B w : ℝ} (hB : ‖jl R n d f‖ ≤ B) (hw : ‖TT R (n + d) σ a u‖ ≤ w) :
    ‖(inner ℂ (jl R n d fun c => TT R n σ (GT.cm R n d c a) (f c)) u : ℂ)‖ ≤ B * (w + 4 * R.lam n * ‖u‖) := by
  have hl := R.lam_pos n
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have h4 := TT_jl n d σ a f
  obtain ⟨J, hJ⟩ : ∃ J, J = jl R n d f := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = jl R n d fun c => TT R n σ (GT.cm R n d c a) (f c) := ⟨_, rfl⟩
  rw [← hJ, ← hq] at h4
  rw [← hJ] at hB
  have h5 : (inner ℂ q u : ℂ) = inner ℂ J (TT R (n + d) σ a u) - inner ℂ (TT R (n + d) σ a J - q) u := by
    rw [← inner_TT, inner_sub_left, sub_sub_cancel]
  have h6 := (norm_inner_le_norm (𝕜 := ℂ) J (TT R (n + d) σ a u)).trans (mul_le_mul hB hw (norm_nonneg _) hB0)
  have h7 := (norm_inner_le_norm (𝕜 := ℂ) (TT R (n + d) σ a J - q) u).trans
    (mul_le_mul_of_nonneg_right (h4.trans (mul_le_mul_of_nonneg_left hB (by positivity))) (norm_nonneg u))
  rw [← hq, h5]
  refine (norm_sub_le _ _).trans ((add_le_add h6 h7).trans (le_of_eq ?_))
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emt R.tw H)

/-- **Two labels whose images split `E_n` in every copy.** -/
theorem split_le {n d : ℕ} {σ : Bool} {a a' : R.P (n + d)}
    (h : ∀ c, Spl R n σ (GT.cm R n d c a) (GT.cm R n d c a')) {u : (R.lv (n + d)).E} {w : ℝ}
    (hw : ‖TT R (n + d) σ a u‖ ≤ w) (hw' : ‖TT R (n + d) σ a' u‖ ≤ w) :
    ‖pj e n (io e (n + d) u)‖ ≤ 2 * Kn R n * (w + 4 * R.lam n * ‖u‖) := by
  have hC0 : 0 ≤ Kn R n := (Kn_pos n).le
  have hl := R.lam_pos n
  have hw0 : 0 ≤ w := (norm_nonneg _).trans hw
  -- it suffices to test with vectors of `E_n`
  have key : ∀ x : (R.lv n).E, ‖(inner ℂ (io e n x) (io e (n + d) u) : ℂ)‖ ≤
      2 * Kn R n * (w + 4 * R.lam n * ‖u‖) * ‖x‖ := fun x => by
    choose g g' hg hg' hx using fun c => h c x
    obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (((√(Fintype.card (GT.Cp R n d)) : ℝ) : ℂ)⁻¹) := ⟨_, rfl⟩
    have hrn : ‖r‖ = (√(Fintype.card (GT.Cp R n d)))⁻¹ := by
      rw [hr, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hf : ∀ G : GT.Cp R n d → (R.lv n).E, (∀ c, ‖G c‖ ≤ Kn R n * ‖x‖) →
        ‖jl R n d fun c => r • G c‖ ≤ Kn R n * ‖x‖ := fun G hG =>
      norm_jl_le R n d (mul_nonneg hC0 (norm_nonneg x)) fun c => by
        rw [norm_smul, hrn]
        exact mul_le_mul_of_nonneg_left (hG c) (inv_nonneg.2 (Real.sqrt_nonneg _))
    have h1 : (jl R n d fun _ => r • x) = (jl R n d fun c => TT R n σ (GT.cm R n d c a) (r • g c)) +
        jl R n d fun c => TT R n σ (GT.cm R n d c a') (r • g' c) := by
      rw [← map_add]
      refine congrArg _ (funext fun c => ?_)
      change r • x = TT R n σ (GT.cm R n d c a) (r • g c) + TT R n σ (GT.cm R n d c a') (r • g' c)
      rw [map_smul, map_smul, ← smul_add, ← hx c]
    rw [← io_jl n e x d, (io e (n + d)).inner_map_map, ← hr, h1, inner_add_left]
    refine (norm_add_le _ _).trans ((add_le_add (summand_le (hf g hg) hw) (summand_le (hf g' hg') hw')).trans
      (le_of_eq ?_))
    ring
  obtain ⟨y, hy⟩ : ∃ y, y = pj e n (io e (n + d) u) := ⟨_, rfl⟩
  have h1 := key y
  rw [← inner_pj, ← hy, inner_self_eq_norm_sq_to_K, norm_pow] at h1
  have h2 : ‖((‖y‖ : ℝ) : ℂ)‖ = ‖y‖ := Complex.norm_of_nonneg (norm_nonneg y)
  have h3 : ‖y‖ * ‖y‖ ≤ 2 * Kn R n * (w + 4 * R.lam n * ‖u‖) * ‖y‖ := by
    refine le_trans (le_of_eq ?_) h1
    rw [← sq]
    exact (congrArg (· ^ 2) h2).symm
  rw [← hy]
  rcases (norm_nonneg y).eq_or_lt with h4 | h4
  · rw [← h4]
    positivity
  · exact le_of_mul_le_mul_right h3 h4

/-- The projections to two levels. -/
theorem pj_pj {n m : ℕ} (h : n ≤ m) (v : H) : pj e n (io e m (pj e m v)) = pj e n v := by
  refine ext_inner_left ℂ fun x => ?_
  obtain ⟨x', hx'⟩ := exists_lift e h x
  rw [inner_pj, inner_pj, ← hx', (io e m).inner_map_map, inner_pj]

/-- **The vector is `0`.** -/
theorem split_zero (σ : Bool) {v : H} {T : ℕ} (h : ∀ n ≥ T, sgn n = σ → ∀ ε : ℝ, 0 < ε → ∃ d, ∃ a a' : R.P (n + d),
    (∀ c, Spl R n σ (GT.cm R n d c a) (GT.cm R n d c a')) ∧ ‖TT R (n + d) σ a (pj e (n + d) v)‖ ≤ ε ∧
      ‖TT R (n + d) σ a' (pj e (n + d) v)‖ ≤ ε) : v = 0 := by
  have h1 : ∀ n ≥ T, sgn n = σ → ‖pj e n v‖ ≤ 8 * (1 / 2) ^ (n + 6) * ‖v‖ := fun n hn hs => by
    have hK := Kn_pos (R := R) n
    have hl := R.lam_pos n
    have h2 : ‖pj e n v‖ ≤ 2 * Kn R n * (4 * R.lam n * ‖v‖) := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨d, a, a', h3, h4, h5⟩ := h n hn hs (δ / (2 * Kn R n)) (by positivity)
      have h6 := split_le e h3 h4 h5
      rw [pj_pj e (Nat.le_add_right n d)] at h6
      have h7 : 2 * Kn R n * (δ / (2 * Kn R n)) = δ := by field_simp
      have h8 : 2 * Kn R n * (4 * R.lam n * ‖pj e (n + d) v‖) ≤ 2 * Kn R n * (4 * R.lam n * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_pj_le e _ v) (by positivity)) (by positivity)
      rw [mul_add, h7] at h6
      linarith
    have h3 : Kn R n * R.lam n ≤ (1 / 2) ^ (n + 6) := R.kap n
    have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg v)
    linarith
  -- the times of the parity in question
  obtain ⟨f, hf, hfs⟩ : ∃ f : ℕ → ℕ, (∀ k, k ≤ f k) ∧ ∀ k, sgn (f k) = σ := by
    cases σ
    · exact ⟨fun k => 2 * k, fun k => by change k ≤ 2 * k; omega, fun k =>
        decide_eq_false (not_not.2 (even_two_mul k))⟩
    · exact ⟨fun k => 2 * k + 1, fun k => by change k ≤ 2 * k + 1; omega, fun k =>
        decide_eq_true (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))⟩
  have hft : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  have h2 : Tendsto (fun k => ‖pj e (f k) v‖) atTop (𝓝 ‖v‖) := by
    refine ((tendsto_io_pj e v).norm.comp hft).congr fun k => ?_
    exact (io e (f k)).norm_map _
  have h3 : Tendsto (fun k => 8 * (1 / 2 : ℝ) ^ (f k + 6) * ‖v‖) atTop (𝓝 0) := by
    have h4 : Tendsto (fun k => f k + 6) atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_right _ _) hft
    have h5 := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp h4).const_mul 8).mul_const ‖v‖
    rwa [mul_zero, zero_mul] at h5
  have h4 : ‖v‖ ≤ 0 := by
    refine le_of_tendsto_of_tendsto h2 h3 ?_
    filter_upwards [eventually_ge_atTop T] with k hk
    exact h1 _ (hk.trans (hf k)) (hfs k)
  exact norm_eq_zero.1 (le_antisymm h4 (norm_nonneg v))

/-- The complement of a projection on the projection of a vector. -/
theorem norm_TT_false_le (m : ℕ) (a : R.P m) (v : H) : ‖TT R m false a (pj e m v)‖ ≤ ‖pp e m a v - v‖ := by
  have h1 : TT R m false a (pj e m v) = -pj e m (pp e m a v - v) := by
    rw [TT_false, map_sub, pp_apply, pj_io, neg_sub]
  rw [h1, norm_neg]
  exact norm_pj_le e m _

theorem norm_TT_true (m : ℕ) (a : R.P m) (v : H) : ‖TT R m true a (pj e m v)‖ = ‖pp e m a v‖ := (norm_pp e m a v).symm

/-- **Intersections.** -/
theorem inf_zero {θ η : ST R} {T : ℕ} (h : ∀ n ≥ T, ∀ a ∈ θ.I n, ∀ b ∈ η.I n, a ⊓ b = ⊥) {v : H} (h1 : v ∈ Hs e θ)
    (h2 : v ∈ Hs e η) : v = 0 := by
  refine split_zero e false (T := T) fun n hn hs ε hε => ?_
  have hev : Even n := not_not.1 (of_decide_eq_false hs)
  obtain ⟨N₁, h3⟩ := near_Ps e θ v hε
  obtain ⟨N₂, h4⟩ := near_Ps e η v hε
  rw [(mem_Hs e).1 h1] at h3
  rw [(mem_Hs e).1 h2] at h4
  refine ⟨N₁ + N₂, θ.b _, η.b _, fun c => spl_inf hev (h n hn _ (θ.cm_mem n _ c _ (θ.b_mem _)) _
    (η.cm_mem n _ c _ (η.b_mem _))), ?_, ?_⟩
  · exact (norm_TT_false_le e _ _ v).trans (h3 _ (by omega) _ (θ.b_mem _))
  · exact (norm_TT_false_le e _ _ v).trans (h4 _ (by omega) _ (η.b_mem _))

/-- **Sums.** -/
theorem sup_zero {θ η : ST R} {T : ℕ} (h : ∀ n ≥ T, ∀ a ∈ θ.I n, ∀ b ∈ η.I n, a ⊔ b = ⊤) {w : H} (h1 : Ps e θ w = 0)
    (h2 : Ps e η w = 0) : w = 0 := by
  refine split_zero e true (T := T) fun n hn hs ε hε => ?_
  have hod : ¬ Even n := of_decide_eq_true hs
  obtain ⟨N₁, h3⟩ := near_Ps e θ w hε
  obtain ⟨N₂, h4⟩ := near_Ps e η w hε
  simp only [h1, sub_zero] at h3
  simp only [h2, sub_zero] at h4
  refine ⟨N₁ + N₂, θ.b _, η.b _, fun c => spl_sup hod (h n hn _ (θ.cm_mem n _ c _ (θ.b_mem _)) _
    (η.cm_mem n _ c _ (η.b_mem _))), ?_, ?_⟩
  · exact (norm_TT_true e _ _ w).le.trans (h3 _ (by omega) _ (θ.b_mem _))
  · exact (norm_TT_true e _ _ w).le.trans (h4 _ (by omega) _ (η.b_mem _))

end FinInv.TreeL
