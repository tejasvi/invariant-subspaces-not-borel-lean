import FinInv.GenRun
import FinInv.CompLatKComm

/-!
# The commutant for a sequence of arbitrary finite lattices

`FinInv/TreeComm.lean` shows for the recursion of `FinInv/SpaceRun.lean` that every operator that commutes with the
limit operator `T` is a strong limit of polynomials in `T`. This file contains the statements and proofs for a run
`R : GT Sig` in the sense of `FinInv/GenRun.lean`, for sequences of arbitrary finite lattices. They are those of
`FinInv/TreeComm.lean`, and explanations and sources are given in `FinInv/CompLatKHat.lean` and
`FinInv/CompLatKComm.lean`.

* `Cmt R`: the properties of a run that are used in addition to those in `GT`: part (e) of the step, the condition on
  `λ_n` that belongs to it, and the growth of the dimension of the blocks.
* `exists_seq_poly`: if `B` commutes with `T` and `‖B‖ ≤ 1`, then `B` is a strong limit of polynomials in `T`.
  `exists_seq`: the same for every operator `B` that commutes with `T`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.TreeL.Comm

open Filter Topology Polynomial FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Gen ISP ISP.Base41 Classical

/-- The additional properties of a run. -/
structure Cmt {Sig : Set ℂ} (R : GT Sig) : Prop where
  okC : ∀ n, OkC Sig n (R.lv n) (R.lam n)
  pe : ∀ n, PE (R.lv n) (R.lam n) (R.lv (n + 1)) (R.V n)
  dim : ∀ n, (R.lv n).d < (R.lv (n + 1)).d

section Poly

variable {Sig : Set ℂ} {R : GT Sig} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (e : Emt R.tw H)

/-- The operator `Ĝ` for an operator on the level `n`. -/
noncomputable def ho (n : ℕ) (G : (R.lv n).E →L[ℂ] (R.lv n).E) : H →L[ℂ] H := e.hat n G

/-- The first approximation. -/
theorem exists_poly_hat (n : ℕ) {G : (R.lv n).E →L[ℂ] (R.lv n).E} (hG : G ∈ (R.lv n).lev.WW 2) :
    ∃ q : ℂ[X], ‖ho e n G - aeval e.T q‖ ≤ 5 / 2 * R.lam n := by
  obtain ⟨q, -, -, h1, h2⟩ := R.cert' e n (fun _ => G) fun _ => hG
  exact ⟨q, (norm_hat_sub_le (𝒯 := R.tw) e n G _ h1 h2).trans (le_of_eq (by ring))⟩

/-- For `S_n`. -/
theorem norm_ho_S_sub_le (n : ℕ) {z : ℂ[X]} (h0 : z.coeff 0 = 0) (hS : aeval (R.lv n).S z = (R.lv n).S) {η : ℝ}
    (hη : 0 ≤ η) (hz : ∀ w ∈ Sig, ‖z.eval w‖ ≤ η / 2) (hl : wt z * R.lam n ≤ η / 2) :
    ‖ho e n (R.lv n).S - aeval e.T z‖ ≤ η := by
  have h1 := e.cert n h0 le_rfl (by linarith) hz
  have h2 : aeval (R.tw.S n) z = (R.lv n).S := hS
  rw [h2] at h1
  refine h1.trans ?_
  have h3 : wt z * R.tw.lam n ≤ η / 2 := hl
  linarith

end Poly

section Comm

variable {Sig : Set ℂ} {R : GT Sig} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (e : Emt R.tw H)

theorem ho_io (n : ℕ) (G : (R.lv n).E →L[ℂ] (R.lv n).E) (x : (R.lv n).E) :
    ho e n G (io e n x) = io e n (G x) := e.hat_self n G x

theorem pj_ho (n : ℕ) (G : (R.lv n).E →L[ℂ] (R.lv n).E) (y : H) : pj e n (ho e n G y) = G (pj e n y) :=
  P_hat (𝒯 := R.tw) e n G y

theorem norm_ho_le (n : ℕ) (G : (R.lv n).E →L[ℂ] (R.lv n).E) : ‖ho e n G‖ ≤ ‖G‖ := e.norm_hat_le n G

theorem ho_add (n : ℕ) (G G' : (R.lv n).E →L[ℂ] (R.lv n).E) : ho e n (G + G') = ho e n G + ho e n G' :=
  hat_add (𝒯 := R.tw) e n G G'

theorem ho_smul (n : ℕ) (c : ℂ) (G : (R.lv n).E →L[ℂ] (R.lv n).E) : ho e n (c • G) = c • ho e n G :=
  hat_smul (𝒯 := R.tw) e n c G

/-- The compression of `B` to `E_n`. -/
noncomputable def cpr (B : H →L[ℂ] H) (n : ℕ) : (R.lv n).E →L[ℂ] (R.lv n).E :=
  pj e n ∘L B ∘L (io e n).toContinuousLinearMap

theorem cpr_apply (B : H →L[ℂ] H) (n : ℕ) (x : (R.lv n).E) : cpr e B n x = pj e n (B (io e n x)) := rfl

variable {B : H →L[ℂ] H} (hB : ‖B‖ ≤ 1)
include hB

theorem norm_cpr_le (n : ℕ) : ‖cpr e B n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [cpr_apply]
  refine (norm_pj_le e n _).trans ((B.le_of_opNorm_le hB _).trans ?_)
  rw [(io e n).norm_map]

/-- **The compression almost commutes.** -/
theorem norm_comm_le (n : ℕ) {G : (R.lv n).E →L[ℂ] (R.lv n).E} {Q : H →L[ℂ] H} (hQ : ∀ x, B (Q x) = Q (B x))
    {η : ℝ} (hη : ‖ho e n G - Q‖ ≤ η) : ‖cpr e B n * G - G * cpr e B n‖ ≤ 2 * η := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h1 : (cpr e B n * G - G * cpr e B n) x =
      pj e n (B ((ho e n G - Q) (io e n x)) - (ho e n G - Q) (B (io e n x))) := by
    rw [_root_.sub_apply, clm_mul_apply, clm_mul_apply, cpr_apply, cpr_apply, ← pj_ho, ← ho_io, ← map_sub,
      _root_.sub_apply, _root_.sub_apply, map_sub B, hQ]
    congr 1
    abel
  have hx : ‖io e n x‖ = ‖x‖ := (io e n).norm_map x
  have hB' : ∀ y, ‖B y‖ ≤ ‖y‖ := fun y => by
    have := B.le_of_opNorm_le hB y
    rwa [one_mul] at this
  rw [h1]
  refine (norm_pj_le e n _).trans ((norm_sub_le _ _).trans ?_)
  have h2 := (hB' _).trans ((ho e n G - Q).le_of_opNorm_le hη (io e n x))
  have h3 := ((ho e n G - Q).le_of_opNorm_le hη (B (io e n x))).trans (mul_le_mul_of_nonneg_left (hB' _) hη0)
  rw [hx] at h2 h3
  linarith

omit hB in
/-- The second approximation. -/
theorem exists_poly_comb (n : ℕ) {K η δ : ℝ} (hK : CoefB (R.lv n) K) (hη : 0 ≤ η) (hKη : K * η ≤ δ) (hδ : δ ≤ 1)
    {z : ℂ[X]} (hz : ‖ho e n (R.lv n).S - aeval e.T z‖ ≤ η) (hl : 5 / 2 * R.lam n ≤ η) {b₀ b₁ : ℂ}
    {g : Om (R.P n) → ℂ[X]} (hg : ∀ p, Polynomial.X ^ 2 ∣ g p) (hC : ‖comb (R.lv n) b₀ b₁ g‖ ≤ 2) :
    ∃ p : ℂ[X], ‖aeval e.T p‖ ≤ 7 ∧
      ∀ x, ‖aeval e.T p (io e n x) - io e n (comb (R.lv n) b₀ b₁ g x)‖ ≤ δ * ‖x‖ := by
  obtain ⟨h1, h2⟩ := hK b₀ b₁ g hg hC
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ p, aeval (R.lv n).S (g p) * (R.lv n).lev.pr p := ⟨_, rfl⟩
  have hcomb : ∀ x, comb (R.lv n) b₀ b₁ g x = b₀ • x + (b₁ • (R.lv n).S + G) x := fun x => by
    rw [comb_apply, ← hG, _root_.add_apply, _root_.smul_apply, add_assoc]
  rw [← hG] at h2
  have ha : 0 < ‖G‖ + 1 := by positivity
  obtain ⟨a, haa⟩ : ∃ a : ℂ, a = ((‖G‖ + 1 : ℝ) : ℂ) := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := haa ▸ Complex.ofReal_ne_zero.2 ha.ne'
  have han : ‖a‖ = ‖G‖ + 1 := by rw [haa, Complex.norm_real, Real.norm_of_nonneg ha.le]
  -- a multiple of `G` in the unit ball
  have hG1 : a⁻¹ • G ∈ (R.lv n).lev.WW 2 := by
    refine ⟨?_, fun p => a⁻¹ • g p, fun p => ?_, ?_⟩
    · rw [norm_smul, norm_inv, han, inv_mul_le_iff₀ ha]
      linarith
    · change Polynomial.X ^ 2 ∣ a⁻¹ • g p
      rw [smul_eq_C_mul]
      exact (hg p).mul_left _
    · rw [hG, Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_mul_assoc]
  obtain ⟨q, hq⟩ := exists_poly_hat e n hG1
  have hq' := hq.trans hl
  obtain ⟨A, hA⟩ : ∃ A, A = b₁ • (R.lv n).S + G := ⟨_, rfl⟩
  have h3 : ho e n A = b₁ • ho e n (R.lv n).S + a • ho e n (a⁻¹ • G) := by
    rw [hA, ho_add, ho_smul, ho_smul, smul_inv_smul₀ ha0]
  have h4 : aeval e.T (C b₀ + b₁ • z + a • q) = b₀ • 1 + b₁ • aeval e.T z + a • aeval e.T q := by
    rw [map_add, map_add, map_smul, map_smul, aeval_C, Algebra.algebraMap_eq_smul_one]
  have h5 : ‖aeval e.T (C b₀ + b₁ • z + a • q) - (b₀ • 1 + ho e n A)‖ ≤ δ := by
    have h6 : aeval e.T (C b₀ + b₁ • z + a • q) - (b₀ • 1 + ho e n A) =
        -(b₁ • (ho e n (R.lv n).S - aeval e.T z) + a • (ho e n (a⁻¹ • G) - aeval e.T q)) := by
      rw [h4, h3, smul_sub, smul_sub]
      abel
    rw [h6, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, han]
    have h7 := mul_le_mul_of_nonneg_left hz (norm_nonneg b₁)
    have h8 := mul_le_mul_of_nonneg_left hq' ha.le
    have h9 := mul_le_mul_of_nonneg_right h2 hη
    linarith
  refine ⟨C b₀ + b₁ • z + a • q, ?_, fun x => ?_⟩
  · have h6 : ‖b₀ • (1 : H →L[ℂ] H)‖ ≤ 2 := by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans h1
    have h7 : ‖A‖ ≤ 4 := by
      have h8 : A = comb (R.lv n) b₀ b₁ g - b₀ • 1 := by
        refine ContinuousLinearMap.ext fun x => ?_
        rw [_root_.sub_apply, hcomb, ← hA]
        exact (add_sub_cancel_left _ _).symm
      have h9 : ‖b₀ • (1 : (R.lv n).E →L[ℂ] (R.lv n).E)‖ ≤ 2 := by
        rw [norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans h1
      rw [h8]
      refine (norm_sub_le _ _).trans ?_
      linarith
    have h8 := (norm_ho_le e n A).trans h7
    have h9 := norm_le_norm_add_norm_sub (b₀ • 1 + ho e n A) (aeval e.T (C b₀ + b₁ • z + a • q))
    rw [norm_sub_rev] at h9
    have h10 := norm_add_le (b₀ • (1 : H →L[ℂ] H)) (ho e n A)
    linarith
  · have h6 : io e n (comb (R.lv n) b₀ b₁ g x) = (b₀ • (1 : H →L[ℂ] H) + ho e n A) (io e n x) := by
      rw [hcomb, ← hA, _root_.add_apply, ho_io, map_add, map_smul]
      rfl
    rw [h6, ← _root_.sub_apply]
    have h7 := ContinuousLinearMap.le_of_opNorm_le _ h5 (io e n x)
    rwa [(io e n).norm_map] at h7

variable (hBT : ∀ x, B (e.T x) = e.T (B x)) (hR : Cmt R)
include hBT hR

/-- **One level.** -/
theorem exists_level_poly (n : ℕ) : ∃ p : ℂ[X], ‖aeval e.T p‖ ≤ 7 ∧ ∀ x : (R.lv n).E,
    ‖aeval e.T p (io e n x) - B (io e n x)‖ ≤ (2 * (1 / (((n + 1 : ℕ) : ℝ) + 1)) + R.lam n) * ‖x‖ +
      ‖io e (n + 1) (pj e (n + 1) (B (io e n x))) - B (io e n x)‖ := by
  have hd : 2 ≤ (R.lv (n + 1)).d := by
    have h1 := (R.lv n).lev.pos
    have h2 := hR.dim n
    omega
  obtain ⟨β, K, η, z, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hR.okC (n + 1) hd
  have hBq : ∀ (q : ℂ[X]) x, B (aeval e.T q x) = aeval e.T q (B x) := aeval_intertwine B hBT
  have hz := norm_ho_S_sub_le e (n + 1) a6 a7 a3 a8 a9
  -- an operator that commutes
  obtain ⟨D₁, b1, b2, b3, b4⟩ := a1 (cpr e B (n + 1)) (norm_cpr_le e hB (n + 1))
    ((norm_comm_le e hB (n + 1) (hBq z) hz).trans a4) fun G hG => by
      obtain ⟨q, hq⟩ := exists_poly_hat e (n + 1) hG
      exact (norm_comm_le e hB (n + 1) (hBq q) (hq.trans a10)).trans a4
  obtain ⟨b₀, b₁, g, c1, c2, c3⟩ := hR.pe n D₁ b1 b3 b4
  have hδ : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hC : ‖comb (R.lv (n + 1)) b₀ b₁ g‖ ≤ 2 := by
    refine c2.trans ?_
    have : R.lam n ≤ 1 := (R.pow n).trans (pow_le_one₀ (by norm_num) (by norm_num))
    linarith
  obtain ⟨p, d1, d2⟩ := exists_poly_comb e (n + 1) a2 a3 a5 hδ hz a10 c1 hC
  refine ⟨p, d1, fun x => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = R.J n x := ⟨_, rfl⟩
  have hyx : ‖y‖ = ‖x‖ := by rw [hy, (R.J n).norm_map]
  have hio : io e (n + 1) y = io e n x := by rw [hy, io_J]
  have h1 := d2 y
  have h2 : ‖D₁ y - comb (R.lv (n + 1)) b₀ b₁ g y‖ ≤ R.lam n * ‖x‖ := by
    have h3 := c3 (cp fun _ => x)
    rw [norm_cp] at h3
    rw [hy]
    exact h3
  have h3 := (cpr e B (n + 1) - D₁).le_of_opNorm_le b2 y
  rw [_root_.sub_apply] at h3
  rw [hyx] at h1 h3
  rw [← hio]
  have h4 : aeval e.T p (io e (n + 1) y) - B (io e (n + 1) y) =
      (aeval e.T p (io e (n + 1) y) - io e (n + 1) (comb (R.lv (n + 1)) b₀ b₁ g y)) -
        io e (n + 1) (D₁ y - comb (R.lv (n + 1)) b₀ b₁ g y) - io e (n + 1) (cpr e B (n + 1) y - D₁ y) +
          (io e (n + 1) (pj e (n + 1) (B (io e (n + 1) y))) - B (io e (n + 1) y)) := by
    rw [map_sub, map_sub, ← cpr_apply]
    abel
  rw [h4]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_))
    le_rfl)
  rw [(io e (n + 1)).norm_map, (io e (n + 1)).norm_map]
  linarith

/-- **Approximation by polynomials.** -/
theorem exists_seq_poly : ∃ p : ℕ → ℂ[X], ∀ x, Tendsto (fun n => aeval e.T (p n) x) atTop (𝓝 (B x)) := by
  choose p hp1 hp2 using exists_level_poly e hB hBT hR
  have hB' : ∀ y, ‖B y‖ ≤ ‖y‖ := fun y => by
    have := B.le_of_opNorm_le hB y
    rwa [one_mul] at this
  -- vectors of the levels
  have h1 : ∀ (j : ℕ) (y : (R.lv j).E),
      Tendsto (fun n => ‖aeval e.T (p n) (io e j y) - B (io e j y)‖) atTop (𝓝 0) := fun j y => by
    have h2 : Tendsto (fun n : ℕ => (2 * (1 / (((n + 1 : ℕ) : ℝ) + 1)) + R.lam n) * ‖y‖ +
        ‖io e (n + 1) (pj e (n + 1) (B (io e j y))) - B (io e j y)‖) atTop (𝓝 ((2 * 0 + 0) * ‖y‖ + 0)) := by
      have h3 : Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact (((h3.const_mul 2).add R.tendsto_lam).mul_const _).add
        ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_io_pj e (B (io e j y)))).comp (tendsto_add_atTop_nat 1))
    rw [mul_zero, add_zero, add_zero, zero_mul] at h2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [eventually_ge_atTop j] with n hn
    obtain ⟨y', hy'⟩ := exists_lift e hn y
    have h3 : ‖y'‖ = ‖y‖ := by rw [← (io e n).norm_map, hy', (io e j).norm_map]
    have h4 := hp2 n y'
    rwa [hy', h3] at h4
  refine ⟨p, fun x => tendsto_iff_norm_sub_tendsto_zero.2 (Metric.tendsto_atTop.2 fun ε hε => ?_)⟩
  obtain ⟨j, -, y, hy⟩ := exists_near e x (show 0 < ε / 16 by positivity) 0
  obtain ⟨N, hN⟩ := ((h1 j y).eventually_lt_const (show 0 < ε / 2 by positivity)).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right, norm_norm]
  have h2 : aeval e.T (p n) x - B x = (aeval e.T (p n) (io e j y) - B (io e j y)) -
      aeval e.T (p n) (io e j y - x) + B (io e j y - x) := by
    rw [map_sub, map_sub]
    abel
  have h3 := (aeval e.T (p n)).le_of_opNorm_le (hp1 n) (io e j y - x)
  have h4 := hB' (io e j y - x)
  have h5 := hN n hn
  rw [h2]
  refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) ?_
  linarith

end Comm

section Main

variable {Sig : Set ℂ} {R : GT Sig} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (e : Emt R.tw H)

/-- **Every operator that commutes with `T`** is a strong limit of polynomials in `T`. -/
theorem exists_seq (hR : Cmt R) {B : H →L[ℂ] H} (hB : B * e.T = e.T * B) :
    ∃ p : ℕ → ℂ[X], ∀ x, Tendsto (fun n => aeval e.T (p n) x) atTop (𝓝 (B x)) := by
  have ha : 0 < ‖B‖ + 1 := by positivity
  obtain ⟨a, haa⟩ : ∃ a : ℂ, a = ((‖B‖ + 1 : ℝ) : ℂ) := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := haa ▸ Complex.ofReal_ne_zero.2 ha.ne'
  have han : ‖a‖ = ‖B‖ + 1 := by rw [haa, Complex.norm_real, Real.norm_of_nonneg ha.le]
  obtain ⟨p, hp⟩ := exists_seq_poly e (B := a⁻¹ • B) (by
    rw [norm_smul, norm_inv, han, inv_mul_le_iff₀ ha]
    linarith) (fun x => by
      have h1 : B (e.T x) = e.T (B x) := DFunLike.congr_fun hB x
      rw [_root_.smul_apply, _root_.smul_apply, map_smul, h1]) hR
  refine ⟨fun n => a • p n, fun x => ?_⟩
  have h1 := (hp x).const_smul a
  rw [_root_.smul_apply, smul_inv_smul₀ ha0] at h1
  refine h1.congr fun n => ?_
  rw [map_smul]
  rfl

end Main

end FinInv.TreeL.Comm
