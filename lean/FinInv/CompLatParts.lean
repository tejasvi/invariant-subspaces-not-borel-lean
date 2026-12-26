import FinInv.SpecCompLatStep
import FinInv.CompLatModule

/-!
# Parts (c) and (d) of the step

The notation is that of `FinInv/CompLatGlue.lean` and `FinInv/SpecCompLatStep.lean`; the level on `E'` is `lft_level`,
for a cyclic nilpotent operator `W` on `F`.

* `jj_mem_lower`, `inner_jj_upper`: the isometries `jj σ` of `Y` are compatible with the lower and the upper spaces.
* `VV_cp`: `V (cp f)` is `∑_σ jj σ y` with the same `y ∈ E^A` for both `σ`, if `f` does not depend on `σ`. So the
  distances in `E'` and in `Y` differ by the factor `√2` (`norm_sum_jj`).
* `part_c`: part (c), from the two estimates of the array.
* `exists_pos`: under the assumptions of part (d) there is `G ∈ 𝒥(E')₁` with `Re ⟨G x, y⟩ > 0`. By `exists_block`
  there is a block `p` in which `x` has a component in the range of `e false`, and in which `y` is not orthogonal to
  some vector `t` in the range of `e true`. By Lemma 4.5 there is `q` with `z² ∣ q` and `q(W) x_p = t`.
* `part_d`: part (d). The set of the pairs `(x, y)` is contained in a compact set of pairs for which such a `G`
  exists.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 FinInv.ContLat ISP.Base41 Classical Filter Topology

section Compatible

variable {P' : Type} [Lattice P'] [BoundedOrder P'] [Fintype P'] {K D Y F : Type} [Fintype K] [NormedAddCommGroup D]
  [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [FiniteDimensional ℂ Y] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {row col : K → P'} (Φ : (PiLp 2 fun _ : K => D) ≃L[ℂ] Y) {e : Bool → (PiLp 2 fun _ : K => D) →ₗᵢ[ℂ] F}
  {lam : Bool → ℝ} (hlam : ∀ σ, lam σ ≠ 0) (horth : ∀ x y, inner ℂ (e false x) (e true y) = 0)
  (hrc : ∀ k, ¬ row k ≤ col k) {W : F →L[ℂ] F} {w : Unit → F} {m : ℕ} (hW : IsLevel W w m)
  (hn : ‖lft row col Φ e hlam W‖ < 1)

theorem gl_mem_bl {P : Om P' → Prop} {f : GB P' F} (hf : ∀ p, ¬ P p → f p = 0) :
    gl row col Φ e hlam f ∈ bl (lft_level Φ hlam hW hn) P := fun p hp => by
  rw [lft_level_pr Φ hlam hW hn, hf p hp]
  have h1 : sg p (0 : F) = 0 := (sgL (F := F) p).map_zero
  rw [h1, map_zero]

theorem eq_zero_of_mem_bl {P : Om P' → Prop} {f : GB P' F}
    (hf : gl row col Φ e hlam f ∈ bl (lft_level Φ hlam hW hn) P) (p : Om P') (hp : ¬ P p) : f p = 0 := by
  have h1 := hf p hp
  rw [lft_level_pr Φ hlam hW hn] at h1
  have h2 := (gl row col Φ e hlam).map_eq_zero_iff.1 h1
  have h3 := congrArg (fun g : GB P' F => g p) h2
  exact (sg_self p (f p)).symm.trans h3

/-- `jj σ` maps the lower space of `L` into the lower space of `L`. -/
theorem jj_mem_lower (σ : Bool) {L : P'} {x : PiLp 2 fun _ : K => D} (hx : ∀ k, ¬ row k ≤ L → x k = 0) :
    jj Φ hlam horth hrc σ (Φ x) ∈ bl (lft_level Φ hlam hW hn) (Sel false L) := by
  rw [jj_apply, ContinuousLinearEquiv.symm_apply_apply]
  refine gl_mem_bl Φ hlam hW hn fun p hp => ?_
  have h1 : rr row x p = 0 := piLp_ext fun k => by
    rw [rr_apply, msk_apply]
    split_ifs with h2
    · exact hx k fun h3 => hp (show p.1.1 ≤ L from h2 ▸ h3)
    · rfl
  change e σ (rr row x p) = 0
  rw [h1, map_zero]

/-- `jj σ` maps the orthogonal complement of the upper space of `L` into that of the upper space of `L`. -/
theorem inner_jj_upper (σ : Bool) {L : P'} {y : Y}
    (hy : ∀ x : PiLp 2 fun _ : K => D, (∀ k, L ≤ col k → x k = 0) → inner ℂ y (Φ x) = 0) {g : GSp row col Φ e lam}
    (hg : g ∈ bl (lft_level Φ hlam hW hn) (Sel true L)) : inner ℂ (jj Φ hlam horth hrc σ y) g = 0 := by
  obtain ⟨f, rfl⟩ := (gl row col Φ e hlam).surjective g
  rw [inner_jj]
  refine hy _ fun k hk => ?_
  rw [cc_coord]
  refine Finset.sum_eq_zero fun p _ => ?_
  split_ifs with h1
  · have h2 := eq_zero_of_mem_bl Φ hlam hW hn hg p fun h3 : ¬ L ≤ p.1.2 => h3 (h1 ▸ hk)
    rw [uu_apply, h2, map_zero]
    rfl
  · rfl

theorem norm_sum_jj (y : Y) : ‖∑ σ, jj Φ hlam horth hrc σ y‖ = √2 * ‖y‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [Fintype.sum_bool, mul_pow, Real.sq_sqrt (by norm_num), norm_add_sq (𝕜 := ℂ), LinearIsometry.norm_map,
    LinearIsometry.norm_map]
  have h1 : inner ℂ (jj Φ hlam horth hrc true y) (jj Φ hlam horth hrc false y) = 0 := by
    rw [← inner_conj_symm, jj_orth, map_zero]
  rw [h1, map_zero]
  ring

theorem iadj_sum_jj (σ : Bool) (y : Y) : iadj (jj Φ hlam horth hrc σ) (∑ σ', jj Φ hlam horth hrc σ' y) = y := by
  rw [map_sum, Finset.sum_eq_single σ]
  · exact iadj_apply _ _
  · intro σ' _ h
    rw [jj_apply, iadj_jj, uu_ee horth, ite_eq_right h.symm, map_zero, map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-! ### The block that is seen from both sides -/

include horth in
/-- An operator in `𝒥(E')₁` with `Re ⟨G x, y⟩ > 0`. -/
theorem exists_pos
    (hreach : ∀ ξ y, iadj (e false) ξ ≠ 0 → ∃ q : ℂ[X], X ^ 2 ∣ q ∧ aeval W q ξ = e true y) {f g : GB P' F}
    (h : ∃ p : Om P', uu e false f p ≠ 0 ∧
      ∃ z, inner ℂ (gl row col Φ e hlam (sg p (e true z))) (gl row col Φ e hlam g) ≠ 0) :
    ∃ G ∈ (lft_level Φ hlam hW hn).WW 2, 0 < (inner ℂ (gl row col Φ e hlam g) (G (gl row col Φ e hlam f))).re := by
  obtain ⟨p, h1, z, h2⟩ := h
  obtain ⟨q, hq1, hq2⟩ := hreach (f p) z h1
  set hL := lft_level Φ hlam hW hn with hLd
  obtain ⟨G₀, hG₀⟩ : ∃ G₀, G₀ = aeval (lft row col Φ e hlam W) q * hL.pr p := ⟨_, rfl⟩
  have h3 : G₀ (gl row col Φ e hlam f) = gl row col Φ e hlam (sg p (e true z)) := by
    rw [hG₀]
    change aeval (lft row col Φ e hlam W) q (hL.pr p (gl row col Φ e hlam f)) = _
    rw [hLd, lft_level_pr Φ hlam hW hn, aeval_algHom_apply, lft_sg, hq2]
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = inner ℂ (gl row col Φ e hlam g) (G₀ (gl row col Φ e hlam f)) := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := by
    rw [ha, h3]
    intro h4
    exact h2 (by rw [← inner_conj_symm, h4, map_zero])
  have hn0 : 0 < ‖G₀‖ + 1 := by positivity
  have ha1 : 0 < ‖a‖ := norm_pos_iff.2 ha0
  -- a multiple of `G₀` of norm at most `1`
  obtain ⟨c, hcd⟩ : ∃ c : ℂ, c = ((‖G₀‖ + 1 : ℝ) : ℂ)⁻¹ * (((‖a‖ : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) a) := ⟨_, rfl⟩
  have hc : ‖c‖ = (‖G₀‖ + 1)⁻¹ := by
    rw [hcd, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real, RCLike.norm_conj, norm_norm,
      inv_mul_cancel₀ ha1.ne', mul_one, Real.norm_of_nonneg hn0.le]
  refine ⟨c • G₀, ⟨?_, fun i => if i = p then C c * q else 0, fun i => ?_, ?_⟩, ?_⟩
  · rw [norm_smul, hc, inv_mul_le_iff₀ hn0]
    linarith
  · dsimp only
    split_ifs
    · exact hq1.mul_left _
    · exact dvd_zero _
  · rw [Finset.sum_eq_single p]
    · dsimp only
      rw [ite_eq_left rfl, map_mul, aeval_C, hG₀, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        smul_mul_assoc]
    · intro i _ hi
      dsimp only
      rw [ite_eq_right hi, map_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [smul_apply, inner_smul_right, ← ha]
    have h4 : c * a = (((‖G₀‖ + 1)⁻¹ * ‖a‖ : ℝ) : ℂ) := by
      have h5 : (starRingEnd ℂ) a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hcd]
      calc ((‖G₀‖ + 1 : ℝ) : ℂ)⁻¹ * (((‖a‖ : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) a) * a =
          ((‖G₀‖ + 1 : ℝ) : ℂ)⁻¹ * (((‖a‖ : ℝ) : ℂ)⁻¹ * ((starRingEnd ℂ) a * a)) := by ring
        _ = _ := by
          rw [h5]
          push_cast
          have h6 : ((‖a‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha1.ne'
          field_simp
    rw [h4, Complex.ofReal_re]
    positivity

/-- A uniform lower bound on a compact set. -/
theorem exists_uniform {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Fintype I]
    [DecidableEq I] {S : V →L[ℂ] V} {v : I → V} {d : ℕ} (hL : IsLevel S v d) {T : Set (V × V)} (hT : IsCompact T)
    (h : ∀ p ∈ T, ∃ G ∈ hL.WW 2, 0 < (inner ℂ p.2 (G p.1)).re) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ p ∈ T, ∃ G ∈ hL.WW 2, μ ≤ (inner ℂ p.2 (G p.1)).re := by
  by_contra hcon
  push Not at hcon
  choose p hp hp' using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨q, hq, ψ, hψ, hlim⟩ := hT.tendsto_subseq hp
  obtain ⟨G, hG, hpos⟩ := h q hq
  have h1 : Continuous fun p : V × V => (inner ℂ p.2 (G p.1)).re :=
    Complex.continuous_re.comp (continuous_snd.inner (G.continuous.comp continuous_fst))
  have h2 := (h1.tendsto q).comp hlim
  have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop
  exact not_le_of_gt hpos (le_of_tendsto_of_tendsto' h2 h3 fun n => (hp' (ψ n) G hG).le)

end Compatible

/-! ### The copies of `E` -/

section Copies

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ} {h : IsLevel S v d}
  {z : D →L[ℂ] D} {φ : A → P' →o P} {s : Bool} {ϱ : ℝ} (a : Arr h z φ s ϱ)
  {e : Bool → (PiLp 2 fun _ : a.K => D) →ₗᵢ[ℂ] F} {lam : Bool → ℝ} (hlam : ∀ σ, lam σ ≠ 0)
  (horth : ∀ x y, inner ℂ (e false x) (e true y) = 0) {W : F →L[ℂ] F} {w : Unit → F} {m : ℕ} (hW : IsLevel W w m)
  (hn : ‖lft a.row a.col a.Φ e hlam W‖ < 1)

/-- The vector of `E^A` with the components `|K|^{-1/2} f α`. -/
noncomputable def ca (f : A → E) : PiLp 2 fun _ : A => E :=
  WithLp.toLp 2 fun α => (((√(Fintype.card (Bool × A)) : ℝ) : ℂ)⁻¹) • f α

theorem VV_cp (f : A → E) : VV a.Φ hlam horth a.not_le (cp fun i : Bool × A => f i.2) =
    ∑ σ, jj a.Φ hlam horth a.not_le σ (WithLp.toLp 2 (ca f, 0)) := VV_apply _ _ _ _ _

theorem norm_ca_le [Nonempty A] (x : E) : √2 * ‖ca (A := A) fun _ => x‖ = ‖x‖ := by
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  refine (pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), PiLp.norm_sq_eq_of_L2]
  have h1 : ∀ α : A, ‖(ca (A := A) fun _ => x) α‖ ^ 2 = ‖x‖ ^ 2 / (2 * Fintype.card A) := fun α => by
    change ‖(((√(Fintype.card (Bool × A)) : ℝ) : ℂ)⁻¹) • x‖ ^ 2 = _
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), Fintype.card_prod, Fintype.card_bool]
    push_cast
    rw [div_eq_inv_mul]
  rw [Finset.sum_congr rfl fun α _ => h1 α, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- **Part (c).** -/
theorem part_c [Nonempty A] (x : E) (L : P') :
    (∃ y ∈ bl (lft_level a.Φ hlam hW hn) (Sel false L),
      ‖VV a.Φ hlam horth a.not_le (cp fun i => selProj h s (φ i.2 L) x) - y‖ ≤ ϱ * ‖x‖) ∧
    ∃ y, (∀ g ∈ bl (lft_level a.Φ hlam hW hn) (Sel true L), inner ℂ y g = 0) ∧
      ‖VV a.Φ hlam horth a.not_le (cp fun i => x - selProj h s (φ i.2 L) x) - y‖ ≤ ϱ * ‖x‖ := by
  have hsum : ∀ (y : YSp A E a.K₀ D) (y' : YSp A E a.K₀ D),
      ‖∑ σ, jj a.Φ hlam horth a.not_le σ y - ∑ σ, jj a.Φ hlam horth a.not_le σ y'‖ = √2 * ‖y - y'‖ := fun y y' => by
    rw [← Finset.sum_sub_distrib, ← norm_sum_jj a.Φ hlam horth a.not_le]
    exact congrArg norm (Finset.sum_congr rfl fun σ _ => ((jj a.Φ hlam horth a.not_le σ).map_sub y y').symm)
  have hx := norm_ca_le (A := A) x
  constructor
  · obtain ⟨x', h1, h2⟩ := a.lower (ca fun _ => x) L
    refine ⟨∑ σ, jj a.Φ hlam horth a.not_le σ (a.Φ x'), Submodule.sum_mem _ fun σ _ =>
      jj_mem_lower a.Φ hlam horth a.not_le hW hn σ h1, ?_⟩
    rw [VV_cp a hlam horth fun α => selProj h s (φ α L) x, hsum, norm_sub_rev]
    have h3 : (WithLp.toLp 2 fun α => selProj h s (φ α L) ((ca (A := A) fun _ => x) α)) =
        ca fun α => selProj h s (φ α L) x := piLp_ext fun α => (selProj h s (φ α L)).map_smul _ x
    rw [h3] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 2)
    rw [← hx]
    linarith
  · obtain ⟨y, h1, h2⟩ := a.upper (ca fun _ => x) L
    refine ⟨∑ σ, jj a.Φ hlam horth a.not_le σ y, fun g hg => ?_, ?_⟩
    · rw [sum_inner]
      exact Finset.sum_eq_zero fun σ _ => inner_jj_upper a.Φ hlam horth a.not_le hW hn σ h1 hg
    · rw [VV_cp a hlam horth fun α => x - selProj h s (φ α L) x, hsum, norm_sub_rev]
      have h3 : (WithLp.toLp 2 fun α => (ca (A := A) fun _ => x) α - selProj h s (φ α L) ((ca (A := A) fun _ => x) α)) =
          ca fun α => x - selProj h s (φ α L) x := piLp_ext fun α => by
        change _ • x - selProj h s (φ α L) (_ • x) = _ • (x - selProj h s (φ α L) x)
        rw [map_smul, smul_sub]
      rw [h3] at h2
      have h4 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 2)
      rw [← hx]
      linarith

/-- **Part (d).** -/
theorem part_d {κ M η : ℝ} (hκ : 0 < κ) (h1 : M < κ * |lam false|)
    (h2 : |lam true| * (1 + Fintype.card (Om P')) * M < κ)
    (h3 : ‖(a.Φ : (PiLp 2 fun _ : a.K => D) →L[ℂ] YSp A E a.K₀ D)‖ * (Fintype.card P' * κ) < η)
    (h4 : ‖(a.Φ.symm : YSp A E a.K₀ D →L[ℂ] PiLp 2 fun _ : a.K => D)‖ * (Fintype.card P' * κ) < η)
    (hreach : ∀ ξ y, iadj (e false) ξ ≠ 0 → ∃ q : ℂ[X], X ^ 2 ∣ q ∧ aeval W q ξ = e true y) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (R : ℝ) (v w : E) (x y : GSp a.row a.col a.Φ e lam), ‖x‖ ≤ M → ‖y‖ ≤ M →
      ‖x - VV a.Φ hlam horth a.not_le (cp fun _ => v)‖ ≤ R → ‖y - VV a.Φ hlam horth a.not_le (cp fun _ => w)‖ ≤ R →
      (∀ b : P', (∀ g ∈ bl (lft_level a.Φ hlam hW hn) (Sel false b),
          √2 * R + √2 * η ≤ ‖VV a.Φ hlam horth a.not_le (cp fun _ => v) - g‖) ∨
        ∀ g, (∀ u ∈ bl (lft_level a.Φ hlam hW hn) (Sel true b), inner ℂ g u = 0) →
          √2 * R + √2 * η ≤ ‖VV a.Φ hlam horth a.not_le (cp fun _ => w) - g‖) →
      ∃ G ∈ (lft_level a.Φ hlam hW hn).WW 2, μ ≤ (inner ℂ y (G x)).re := by
  set j := jj a.Φ hlam horth a.not_le with hj
  -- the compact set
  let T₁ : P' → Set (GSp a.row a.col a.Φ e lam × GSp a.row a.col a.Φ e lam) := fun b =>
    {p | ∀ x' : PiLp 2 fun _ : a.K => D, (∀ k, ¬ a.row k ≤ b → x' k = 0) → η ≤ ‖iadj (j false) p.1 - a.Φ x'‖}
  let T₂ : P' → Set (GSp a.row a.col a.Φ e lam × GSp a.row a.col a.Φ e lam) := fun b =>
    {p | ∀ y' : YSp A E a.K₀ D, (∀ x : PiLp 2 fun _ : a.K => D, (∀ k, b ≤ a.col k → x k = 0) →
      inner ℂ y' (a.Φ x) = 0) → η ≤ ‖iadj (j true) p.2 - y'‖}
  let T : Set (GSp a.row a.col a.Φ e lam × GSp a.row a.col a.Φ e lam) :=
    (Metric.closedBall 0 M ×ˢ Metric.closedBall 0 M) ∩ ⋂ b, (T₁ b ∪ T₂ b)
  have hT : IsCompact T := by
    refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right (isClosed_iInter fun b =>
      IsClosed.union ?_ ?_)
    · have e1 : T₁ b = ⋂ x' : PiLp 2 fun _ : a.K => D, ⋂ _ : ∀ k, ¬ a.row k ≤ b → x' k = 0,
          {p | η ≤ ‖iadj (j false) p.1 - a.Φ x'‖} := by
        ext p
        simp only [T₁, Set.mem_ofPred_eq, Set.mem_iInter]
      rw [e1]
      exact isClosed_iInter fun x' => isClosed_iInter fun _ => isClosed_le continuous_const
        (((iadj (j false)).continuous.comp continuous_fst).sub continuous_const).norm
    · have e1 : T₂ b = ⋂ y' : YSp A E a.K₀ D, ⋂ _ : ∀ x : PiLp 2 fun _ : a.K => D, (∀ k, b ≤ a.col k → x k = 0) →
          inner ℂ y' (a.Φ x) = 0, {p | η ≤ ‖iadj (j true) p.2 - y'‖} := by
        ext p
        simp only [T₂, Set.mem_ofPred_eq, Set.mem_iInter]
      rw [e1]
      exact isClosed_iInter fun y' => isClosed_iInter fun _ => isClosed_le continuous_const
        (((iadj (j true)).continuous.comp continuous_snd).sub continuous_const).norm
  obtain ⟨μ, hμ, h5⟩ := exists_uniform (lft_level a.Φ hlam hW hn) hT fun p hp => by
    obtain ⟨x, y⟩ := p
    obtain ⟨f, rfl⟩ := (gl a.row a.col a.Φ e hlam).surjective x
    obtain ⟨g, rfl⟩ := (gl a.row a.col a.Φ e hlam).surjective y
    obtain ⟨⟨hf, hg⟩, hsep⟩ := hp
    refine exists_pos a.Φ hlam horth hW hn hreach (exists_block a.Φ hlam horth hκ h1 h2 h3 h4
      (mem_closedBall_zero_iff.1 hf) (mem_closedBall_zero_iff.1 hg) fun b => ?_)
    rintro ⟨x', hx', hx''⟩ ⟨y', hy', hy''⟩
    rcases Set.mem_iInter.1 hsep b with h6 | h6
    · have h7 := h6 x' hx'
      change η ≤ ‖iadj (jj a.Φ hlam horth a.not_le false) (gl a.row a.col a.Φ e hlam f) - a.Φ x'‖ at h7
      rw [iadj_jj] at h7
      linarith
    · have h7 := h6 y' hy'
      change η ≤ ‖iadj (jj a.Φ hlam horth a.not_le true) (gl a.row a.col a.Φ e hlam g) - y'‖ at h7
      rw [iadj_jj] at h7
      linarith
  refine ⟨μ, hμ, fun R v w x y hx hy hxv hyw hsep => h5 (x, y) ⟨⟨mem_closedBall_zero_iff.2 hx,
    mem_closedBall_zero_iff.2 hy⟩, Set.mem_iInter.2 fun b => ?_⟩⟩
  have hs2 : (0 : ℝ) < √2 := by positivity
  -- distances in `E'` and in `Y`
  have key : ∀ (σ : Bool) (v : E) (x : GSp a.row a.col a.Φ e lam) (y' : YSp A E a.K₀ D),
      ‖x - VV a.Φ hlam horth a.not_le (cp fun _ => v)‖ ≤ R →
      √2 * R + √2 * η ≤ ‖VV a.Φ hlam horth a.not_le (cp fun _ => v) - ∑ σ, j σ y'‖ → η ≤ ‖iadj (j σ) x - y'‖ := by
    intro σ v x y' g1 g2
    set y₀ : YSp A E a.K₀ D := WithLp.toLp 2 (ca fun _ => v, 0) with hy₀
    have g3 : VV a.Φ hlam horth a.not_le (cp fun _ => v) = ∑ σ, j σ y₀ := VV_cp a hlam horth fun _ => v
    rw [g3] at g1 g2
    have g4 : ∑ σ, j σ y₀ - ∑ σ, j σ y' = ∑ σ, j σ (y₀ - y') := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun σ _ => ((j σ).map_sub y₀ y').symm
    rw [g4, norm_sum_jj, ← mul_add] at g2
    have g5 := le_of_mul_le_mul_left g2 hs2
    have g6 : ‖iadj (j σ) x - y₀‖ ≤ R := by
      have g7 : iadj (j σ) x - y₀ = iadj (j σ) (x - ∑ σ, j σ y₀) := by
        rw [map_sub, iadj_sum_jj]
      rw [g7]
      exact (norm_iadj_le _ _).trans g1
    have g7 := norm_sub_le_norm_sub_add_norm_sub y₀ (iadj (j σ) x) y'
    rw [norm_sub_rev y₀ (iadj (j σ) x)] at g7
    linarith
  rcases hsep b with h6 | h6
  · refine Or.inl fun x' hx' => key false v x (a.Φ x') hxv (h6 _ ?_)
    exact Submodule.sum_mem _ fun σ _ => jj_mem_lower a.Φ hlam horth a.not_le hW hn σ hx'
  · refine Or.inr fun y' hy' => key true w y y' hyw (h6 _ fun u hu => ?_)
    rw [sum_inner]
    exact Finset.sum_eq_zero fun σ _ => inner_jj_upper a.Φ hlam horth a.not_le hW hn σ hy' hu

end Copies

end FinInv.CompLat
