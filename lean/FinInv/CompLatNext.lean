import FinInv.CompLatParts

/-!
# One step of the construction

`next : stmt_next` (`FinInv/SpecCompLatStep.lean`): **Proposition 4.6**, (a) to (d), of T. S. Tomar, "Compact lattices
of invariant subspaces", version 3.

The order of the choices is that of the paper: first the size `t` of the operator `z` on `D` (`exists_module`), then
the array (`exists_arr`), then the numbers `λ_false` (large) and `λ_true` (small) for the norm of `E'`; these
determine the constants that compare this norm with the norm of the orthogonal sum. Then the space `F` for the blocks
is chosen (`exists_blk`), with an error `θ` that is small in comparison with these constants. The operator `S'` acts
on every block as the cyclic nilpotent operator on `F`.

* `near_copies`: an operator on `F` that acts on the copies by `g_τ(z)` is lifted to an operator that is close to the
  corresponding operator on the copies of `E`. With `g_τ = z` this gives (a) (`part_a`), with the polynomials
  of `exists_coeff` it gives (b) (`part_b`).
* (c) and (d) are `part_c` and `part_d` in `FinInv/CompLatParts.lean`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 FinInv.ContLat ISP.Base41 Classical

section Near

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ} {h : IsLevel S v d}
  {z : D →L[ℂ] D} {φ : A → P' →o P} {s : Bool} {ϱ : ℝ} (a : Arr h z φ s ϱ)
  {e : Bool → (PiLp 2 fun _ : a.K => D) →ₗᵢ[ℂ] F} {lam : Bool → ℝ} (hlam : ∀ σ, lam σ ≠ 0)
  (horth : ∀ x y, inner ℂ (e false x) (e true y) = 0)

theorem norm_bd_le {ι V : Type} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {G : ι → V →L[ℂ] V} {c : ℝ} (hc : 0 ≤ c) (hG : ∀ i, ‖G i‖ ≤ c) : ‖bd G‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc fun _ => norm_le_of_apply hc fun i =>
    ((G i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hG i) (norm_nonneg _))

theorem bd_msk {K : Type} [Fintype K] (G : K → D →L[ℂ] D) (P : K → Prop) (x : PiLp 2 fun _ : K => D) :
    bd G (msk P x) = msk P (bd G x) := piLp_ext fun k => by
  rw [bd_apply, msk_apply, msk_apply, bd_apply]
  split_ifs
  · rfl
  · exact map_zero _

/-- Operators that act on the copies by polynomials of `z`. -/
theorem near_copies {Z : F →L[ℂ] F} {c : ℝ} (hc : 0 ≤ c) (hZ1 : ∀ σ x, Z (e σ x) = 0)
    (hZ2 : ∀ σ x, iadj (e σ) (Z x) = 0) (hZ : ‖Z‖ ≤ c) (g : Bool → A × Om P → ℂ[X])
    (hg : ∀ σ τ, ‖aeval z (g σ τ)‖ ≤ c) :
    ‖lft a.row a.col a.Φ e hlam (∑ σ, cj (e σ) (bd fun k => aeval z (g σ (a.ty k))) + Z) -
      cj (VV a.Φ hlam horth a.not_le) (bd fun i => ∑ p, aeval S (g i.1 (i.2, p)) * h.pr p)‖ ≤ c := by
  rw [cj_VV]
  exact norm_lft_sub_le a.Φ hlam horth a.not_le hc (fun σ P x => bd_msk _ P x) hZ1 hZ2
    (fun σ => norm_bd_le hc fun k => hg σ _) hZ fun σ x => act_near a (g σ) hc (hg σ) x

theorem iadj_VV_rb {κ : Type} [Fintype κ] {r : κ → F} (hre : ∀ σ k, iadj (e σ) (r k) = 0) (q : Om P' × κ) :
    iadj (VV a.Φ hlam horth a.not_le) (rb a.row a.col a.Φ e hlam r q) = 0 := piLp_ext fun i => by
  unfold rb
  rw [iadj_VV, uu_sg_eq_zero (fun σ => hre σ q.2), map_zero, map_zero]
  rfl

theorem lft_sub (T T' : F →L[ℂ] F) : lft a.row a.col a.Φ e hlam (T - T') =
    lft a.row a.col a.Φ e hlam T - lft a.row a.col a.Φ e hlam T' :=
  ContinuousLinearMap.ext fun x => by
    obtain ⟨f, rfl⟩ := (gl a.row a.col a.Φ e hlam).surjective x
    rw [_root_.sub_apply, lft_gl, lft_gl, lft_gl, ← ContinuousLinearEquiv.map_sub]
    rfl

theorem lft_add (T T' : F →L[ℂ] F) : lft a.row a.col a.Φ e hlam (T + T') =
    lft a.row a.col a.Φ e hlam T + lft a.row a.col a.Φ e hlam T' :=
  ContinuousLinearMap.ext fun x => by
    obtain ⟨f, rfl⟩ := (gl a.row a.col a.Φ e hlam).surjective x
    rw [_root_.add_apply, lft_gl, lft_gl, lft_gl, ← ContinuousLinearEquiv.map_add]
    rfl

/-- **Part (a).** -/
theorem part_a {W Z : F →L[ℂ] F} {κ : Type} [Fintype κ] {r : κ → F} {ν : κ → ℂ} {t θ : ℝ} (ht : 0 ≤ t)
    (hZ1 : ∀ σ x, Z (e σ x) = 0) (hZ2 : ∀ σ x, iadj (e σ) (Z x) = 0) (hZ : ‖Z‖ ≤ t) (hz : ‖z‖ ≤ t)
    (hre : ∀ σ k, iadj (e σ) (r k) = 0) (hW : ‖W - (∑ σ, cj (e σ) (bd fun _ => z) + Z + dgo r ν)‖ ≤ θ) :
    ‖lft a.row a.col a.Φ e hlam W - (cj (VV a.Φ hlam horth a.not_le) (bd fun _ => S) +
      dgo (rb a.row a.col a.Φ e hlam r) fun q => ν q.2)‖ ≤ cst₁ a.Φ lam P' * cst₂ a.Φ lam P' * θ + t := by
  have g1 := near_copies a hlam horth ht hZ1 hZ2 hZ (fun _ _ => X) fun _ _ => by rwa [aeval_X]
  have g2 : (fun i : Bool × A => ∑ p, aeval S (X : ℂ[X]) * h.pr p) = fun _ => S := funext fun _ => by
    rw [← Finset.mul_sum, h.sum_pr, mul_one, aeval_X]
  rw [g2] at g1
  simp only [aeval_X] at g1
  have g3 := (norm_lft_le (row := a.row) (col := a.col) a.Φ (e := e) hlam
    (W - (∑ σ, cj (e σ) (bd fun _ => z) + Z + dgo r ν))).trans
      (mul_le_mul_of_nonneg_left hW (mul_nonneg (cst₁_nonneg a.Φ) (cst₂_nonneg a.Φ)))
  rw [lft_sub, lft_add a hlam _ (dgo r ν), lft_dgo a.Φ hlam hre] at g3
  generalize lft a.row a.col a.Φ e hlam (∑ σ, cj (e σ) (bd fun _ => z) + Z) = T₀ at g1 g3
  generalize cj (VV a.Φ hlam horth a.not_le) (bd fun _ => S) = T₁ at g1 ⊢
  generalize dgo (rb a.row a.col a.Φ e hlam r) (fun q => ν q.2) = T₂ at g3 ⊢
  have g4 : lft a.row a.col a.Φ e hlam W - (T₁ + T₂) =
      (lft a.row a.col a.Φ e hlam W - (T₀ + T₂)) + (T₀ - T₁) := by abel
  rw [g4]
  exact (norm_add_le _ _).trans (add_le_add g3 g1)

/-- **Part (b)**, before the norm is adjusted. -/
theorem part_b {W : F →L[ℂ] F} {c θ : ℝ} (hc : 0 ≤ c) {G : Bool × A → E →L[ℂ] E} {g : Bool × A → Om P → ℂ[X]}
    (hG : ∀ i, G i = ∑ p, aeval S (g i p) * h.pr p) (hg : ∀ i p, ‖aeval z (g i p)‖ ≤ c) {q : ℂ[X]}
    (hq : ‖aeval W q - ∑ σ, cj (e σ) (bd fun k => aeval z (g (σ, (a.ty k).1) (a.ty k).2))‖ ≤ θ) :
    ‖aeval (lft a.row a.col a.Φ e hlam W) q - cj (VV a.Φ hlam horth a.not_le) (bd G)‖ ≤
      cst₁ a.Φ lam P' * cst₂ a.Φ lam P' * θ + c := by
  have g1 := near_copies a hlam horth (Z := 0) hc (fun _ _ => rfl) (fun _ _ => map_zero _) (by rwa [norm_zero])
    (fun σ τ => g (σ, τ.1) τ.2) fun σ τ => hg _ _
  have g2 : (fun i : Bool × A => ∑ p, aeval S (g (i.1, i.2) p) * h.pr p) = G := funext fun i => (hG i).symm
  dsimp only at g1
  rw [g2, add_zero] at g1
  have g3 := (norm_lft_le (row := a.row) (col := a.col) a.Φ (e := e) hlam
    (aeval W q - ∑ σ, cj (e σ) (bd fun k => aeval z (g (σ, (a.ty k).1) (a.ty k).2)))).trans
      (mul_le_mul_of_nonneg_left hq (mul_nonneg (cst₁_nonneg a.Φ) (cst₂_nonneg a.Φ)))
  rw [lft_sub, ← aeval_algHom_apply] at g3
  generalize lft a.row a.col a.Φ e hlam
    (∑ σ, cj (e σ) (bd fun k => aeval z (g (σ, (a.ty k).1) (a.ty k).2))) = T₀ at g1 g3
  exact (norm_sub_le_norm_sub_add_norm_sub _ T₀ _).trans (add_le_add g3 g1)

end Near

/-- The numbers `λ_false`, `λ_true` and `κ`. -/
theorem exists_lam_pair {M η x y : ℝ} {n m : ℕ} (hM : 0 < M) (hη : 0 < η) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ (κ : ℝ) (lam : Bool → ℝ), 0 < κ ∧ (∀ σ, lam σ ≠ 0) ∧ M < κ * |lam false| ∧ |lam true| * (1 + n) * M < κ ∧
      x * (m * κ) < η ∧ y * (m * κ) < η := by
  set κ : ℝ := η / ((x + y + 1) * (m + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have h1 : κ * ((x + y + 1) * (m + 1)) = η := div_mul_cancel₀ _ (by positivity)
  have hf : 0 < M / κ + 1 := by positivity
  have ht : 0 < κ / ((1 + n) * M + 1) := by positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨κ, fun σ => if σ then κ / ((1 + n) * M + 1) else M / κ + 1, hκ0, fun σ => ?_, ?_, ?_, ?_, ?_⟩
  · cases σ
    · exact hf.ne'
    · exact ht.ne'
  · change M < κ * |M / κ + 1|
    rw [abs_of_pos hf, mul_add, mul_div_cancel₀ _ hκ0.ne', mul_one]
    linarith
  · change |κ / ((1 + n) * M + 1)| * (1 + n) * M < κ
    rw [abs_of_pos ht]
    have h2 : κ / ((1 + n) * M + 1) * ((1 + n) * M + 1) = κ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  · nlinarith [mul_nonneg hx hm, mul_nonneg hy hm, mul_nonneg hκ0.le (mul_nonneg hy hm), mul_nonneg hκ0.le hm,
      mul_nonneg hκ0.le hx, mul_nonneg hκ0.le hy]
  · nlinarith [mul_nonneg hx hm, mul_nonneg hy hm, mul_nonneg hκ0.le (mul_nonneg hx hm), mul_nonneg hκ0.le hm,
      mul_nonneg hκ0.le hx, mul_nonneg hκ0.le hy]

/-- An operator close to a contraction is replaced by a multiple that is a contraction. -/
theorem exists_scale {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {B Δ : V →L[ℂ] V} {δ : ℝ} (hδ : 0 < δ)
    (h1 : ‖B - Δ‖ ≤ δ) (h2 : ‖Δ‖ ≤ 1) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ‖(s : ℂ) • B‖ ≤ 1 ∧ ‖(s : ℂ) • B - Δ‖ ≤ 2 * δ := by
  have h3 : ‖B‖ ≤ 1 + δ := by
    have h4 : ‖B‖ ≤ ‖B - Δ‖ + ‖Δ‖ := by simpa using norm_add_le (B - Δ) Δ
    linarith
  have hs0 : 0 < (1 + δ)⁻¹ := by positivity
  have hs1 : (1 + δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hs2 : (1 + δ)⁻¹ * (1 + δ) = 1 := inv_mul_cancel₀ (by positivity)
  have hsn : ‖(((1 + δ)⁻¹ : ℝ) : ℂ)‖ = (1 + δ)⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg hs0.le]
  refine ⟨(1 + δ)⁻¹, hs0, hs1, ?_, ?_⟩
  · rw [norm_smul, hsn]
    nlinarith
  · have e : (((1 + δ)⁻¹ : ℝ) : ℂ) • B - Δ = (((1 + δ)⁻¹ : ℝ) : ℂ) • (B - Δ) - ((1 - (1 + δ)⁻¹ : ℝ) : ℂ) • Δ := by
      rw [smul_sub, Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
      abel
    have h7 : ‖((1 - (1 + δ)⁻¹ : ℝ) : ℂ) • Δ‖ ≤ (1 - (1 + δ)⁻¹) * 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
    have h8 : ‖(((1 + δ)⁻¹ : ℝ) : ℂ) • (B - Δ)‖ ≤ δ := by
      rw [norm_smul, hsn]
      nlinarith [norm_nonneg (B - Δ)]
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    nlinarith

/-- The size `t` of the operator `z`. -/
theorem exists_size {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ≤ δ / 4 ∧ c * t ≤ δ / 4 ∧ c * t ≤ 1 / 2 := by
  have h0 : 0 < min (1 / 2) (δ / 4) := lt_min (by norm_num) (by linarith)
  have h1 : min (1 / 2) (δ / 4) / (c + 1) * (c + 1) = min (1 / 2) (δ / 4) := div_mul_cancel₀ _ (by positivity)
  have h2 : 0 < min (1 / 2) (δ / 4) / (c + 1) := by positivity
  have h3 := min_le_left (1 / 2) (δ / 4)
  have h4 := min_le_right (1 / 2) (δ / 4)
  generalize min (1 / 2) (δ / 4) / (c + 1) = t at *
  have h5 : 0 ≤ c * t := mul_nonneg hc h2.le
  refine ⟨t, h2, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem scale_le {c x C : ℝ} (h1 : c ≤ 1) (hx : 0 ≤ x) (h : x ≤ C) : c * x ≤ C :=
  (mul_le_of_le_one_left hx h1).trans h

section Assembly

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ} {h : IsLevel S v d}
  {z : D →L[ℂ] D} {φ : A → P' →o P} {s : Bool} {ϱ : ℝ} (a : Arr h z φ s ϱ)
  {e : Bool → (PiLp 2 fun _ : a.K => D) →ₗᵢ[ℂ] F} {lam : Bool → ℝ} (hlam : ∀ σ, lam σ ≠ 0)
  (horth : ∀ x y, inner ℂ (e false x) (e true y) = 0)

/-- The operator `S'` is a contraction. -/
theorem norm_lt_one {Sig : Set ℂ} (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) {W : F →L[ℂ] F} {κ : Type} [Fintype κ] {r : κ → F}
    {ν : κ → ℂ} (hr : Orthonormal ℂ r) (hre : ∀ σ k, iadj (e σ) (r k) = 0) (hν : ∀ k, ν k ∈ Sig) {δ : ℝ}
    (hδ : max ‖S‖ (1 / 8) + δ < 1)
    (hW : ‖lft a.row a.col a.Φ e hlam W - (cj (VV a.Φ hlam horth a.not_le) (bd fun _ => S) +
      dgo (rb a.row a.col a.Φ e hlam r) fun q => ν q.2)‖ ≤ δ) : ‖lft a.row a.col a.Φ e hlam W‖ < 1 := by
  have g1 : ‖cj (VV a.Φ hlam horth a.not_le) (bd fun _ => S) + dgo (rb a.row a.col a.Φ e hlam r) fun q => ν q.2‖ ≤
      max ‖S‖ (1 / 8) :=
    norm_cj_add_dgo_le (orthonormal_rb a.Φ hlam hr hre) (iadj_VV_rb a hlam horth hre)
      ((norm_nonneg _).trans (le_max_left _ _)) ((norm_bd_le (norm_nonneg _) fun _ => le_rfl).trans (le_max_left _ _))
      fun q => (hS8 _ (hν q.2)).trans (le_max_right _ _)
  generalize cj (VV a.Φ hlam horth a.not_le) (bd fun _ => S) + dgo (rb a.row a.col a.Φ e hlam r) (fun q => ν q.2) = T
    at hW g1
  have g2 : ‖lft a.row a.col a.Φ e hlam W‖ ≤ ‖lft a.row a.col a.Φ e hlam W - T‖ + ‖T‖ := by
    simpa using norm_add_le (lft a.row a.col a.Φ e hlam W - T) T
  linarith

/-- **Part (b).** -/
theorem part_b' {W : F →L[ℂ] F} {w : Unit → F} {m : ℕ} (hW : IsLevel W w m) (hn : ‖lft a.row a.col a.Φ e hlam W‖ < 1)
    {c θ δ C ε : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (h1 : cst₁ a.Φ lam P' * cst₂ a.Φ lam P' * θ + c ≤ δ) {Sig : Set ℂ}
    {G : Bool × A → E →L[ℂ] E} (hG1 : ∀ i, ‖G i‖ ≤ 1) {g : Bool × A → Om P → ℂ[X]}
    (hG : ∀ i, G i = ∑ p, aeval S (g i p) * h.pr p) (hg : ∀ i p, ‖aeval z (g i p)‖ ≤ c) {q : ℂ[X]} (q1 : X ^ 2 ∣ q)
    (q2 : wt q ≤ C) (q3 : ∀ x ∈ Sig, ‖q.eval x‖ ≤ ε)
    (hq : ‖aeval W q - ∑ σ, cj (e σ) (bd fun k => aeval z (g (σ, (a.ty k).1) (a.ty k).2))‖ ≤ θ) :
    ∃ q' : ℂ[X], X ^ 2 ∣ q' ∧ wt q' ≤ C ∧ (∀ x ∈ Sig, ‖q'.eval x‖ ≤ ε) ∧
      aeval (lft a.row a.col a.Φ e hlam W) q' ∈ (lft_level a.Φ hlam hW hn).WW 2 ∧
        ‖aeval (lft a.row a.col a.Φ e hlam W) q' - cj (VV a.Φ hlam horth a.not_le) (bd G)‖ ≤ 2 * δ := by
  have g9 := (part_b a hlam horth hc hG hg hq).trans h1
  obtain ⟨c, c1, c2, c3, c4⟩ := exists_scale hδ g9 ((norm_cj_le _ _).trans (norm_bd_le zero_le_one hG1))
  have hcn : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg c1.le]
  have hdvd : X ^ 2 ∣ (c : ℂ) • q := by
    rw [smul_eq_C_mul]
    exact q1.mul_left _
  have hae : aeval (lft a.row a.col a.Φ e hlam W) ((c : ℂ) • q) =
      (c : ℂ) • aeval (lft a.row a.col a.Φ e hlam W) q := map_smul _ _ _
  refine ⟨(c : ℂ) • q, hdvd, ?_, fun x hx => ?_, IsLevel.aeval_mem_WW _ hdvd ?_, ?_⟩
  · rw [wt_smul, hcn]
    exact scale_le c2 (wt_nonneg q) q2
  · rw [eval_smul, smul_eq_mul, norm_mul, hcn]
    exact scale_le c2 (norm_nonneg _) (q3 x hx)
  · rw [hae]
    exact c3
  · rw [hae]
    exact c4

/-- **Part (b)**, with the space for the blocks. -/
theorem part_b'' {c t θ ε δ : ℝ} {Sig : Set ℂ} {Xi : Finset ℂ} (b : Blk a.K z c t θ ε Sig Xi)
    (hn : ‖lft a.row a.col a.Φ b.e hlam b.W‖ < 1) {c' : ℝ} (hc' : 0 ≤ c') (hc'2 : c' ≤ 1 / 2) (hδ : 0 < δ)
    (h1 : cst₁ a.Φ lam P' * cst₂ a.Φ lam P' * θ + c' ≤ δ)
    (hcoeff : ∀ G ∈ h.WW 2, ∃ g : Om P → ℂ[X], (∀ p, X ^ 2 ∣ g p) ∧ (∀ p, wt (g p) ≤ c) ∧
      G = ∑ p, aeval S (g p) * h.pr p ∧ ∀ p, ‖aeval z (g p)‖ ≤ c') :
    ∃ C : ℝ, 0 < C ∧ ∀ G : Bool × A → E →L[ℂ] E, (∀ i, G i ∈ h.WW 2) →
      ∃ q : ℂ[X], X ^ 2 ∣ q ∧ wt q ≤ C ∧ (∀ x ∈ Sig, ‖q.eval x‖ ≤ ε) ∧
        aeval (lft a.row a.col a.Φ b.e hlam b.W) q ∈ (lft_level a.Φ hlam b.lev hn).WW 2 ∧
          ‖aeval (lft a.row a.col a.Φ b.e hlam b.W) q - cj (VV a.Φ hlam b.orth a.not_le) (bd G)‖ ≤ 2 * δ := by
  obtain ⟨C, hC, hlift⟩ := b.lift
  refine ⟨C, hC, fun G hG => ?_⟩
  choose g g1 g2 g3 g4 using fun i => hcoeff (G i) (hG i)
  obtain ⟨q, q1, q2, q3, q4⟩ := hlift (fun σ k => g (σ, (a.ty k).1) (a.ty k).2) fun σ k =>
    ⟨g1 _ _, g2 _ _, (g4 _ _).trans hc'2⟩
  exact part_b' a hlam b.orth b.lev hn hc' hδ h1 (fun i => (hG i).1) g3 g4 q1 q2 q3 q4

/-- **Part (d)**, with the numbers of the statement. -/
theorem part_d' {W : F →L[ℂ] F} {w : Unit → F} {m : ℕ} (hW : IsLevel W w m) (hn : ‖lft a.row a.col a.Φ e hlam W‖ < 1)
    {κ ε : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (h1 : 1 / ε < κ * |lam false|)
    (h2 : |lam true| * (1 + Fintype.card (Om P')) * (1 / ε) < κ)
    (h3 : ‖(a.Φ : (PiLp 2 fun _ : a.K => D) →L[ℂ] YSp A E a.K₀ D)‖ * (Fintype.card P' * κ) < ε / 2)
    (h4 : ‖(a.Φ.symm : YSp A E a.K₀ D →L[ℂ] PiLp 2 fun _ : a.K => D)‖ * (Fintype.card P' * κ) < ε / 2)
    (hreach : ∀ ξ y, iadj (e false) ξ ≠ 0 → ∃ q : ℂ[X], X ^ 2 ∣ q ∧ aeval W q ξ = e true y) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (R : ℝ) (v w : E) (x y : GSp a.row a.col a.Φ e lam), ‖x‖ ≤ 1 / ε → ‖y‖ ≤ 1 / ε →
      ‖x - VV a.Φ hlam horth a.not_le (cp fun _ => v)‖ ≤ R → ‖y - VV a.Φ hlam horth a.not_le (cp fun _ => w)‖ ≤ R →
      (∀ b : P', (∀ g ∈ bl (lft_level a.Φ hlam hW hn) (Sel false b),
          √2 * R + ε ≤ ‖VV a.Φ hlam horth a.not_le (cp fun _ => v) - g‖) ∨
        ∀ g, (∀ u ∈ bl (lft_level a.Φ hlam hW hn) (Sel true b), inner ℂ g u = 0) →
          √2 * R + ε ≤ ‖VV a.Φ hlam horth a.not_le (cp fun _ => w) - g‖) →
      ∃ G ∈ (lft_level a.Φ hlam hW hn).WW 2, μ ≤ (inner ℂ y (G x)).re := by
  obtain ⟨μ, hμ, h5⟩ := part_d a hlam horth hW hn hκ h1 h2 h3 h4 hreach
  refine ⟨μ, hμ, fun R v w x y hx hy hxv hyw hsep => h5 R v w x y hx hy hxv hyw fun p => ?_⟩
  have h2 : √2 * R + √2 * (ε / 2) ≤ √2 * R + ε := by
    have h3 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    nlinarith
  exact (hsep p).imp (fun h g hg => h2.trans (h g hg)) fun h g hg => h2.trans (h g hg)

end Assembly

/-- **One step**: Proposition 4.6, (a) to (d). -/
theorem next : stmt_next := by
  intro P P' A _ _ _ _ _ _ _ _ _ lv φ hb ht s ϱ δ ε hϱ hδ hε hε1 Sig hJ hSc h0S hS8 Xi hXi
  -- a smaller error
  have hWn : max ‖lv.S‖ (1 / 8) < 1 := max_lt lv.lev.norm (by norm_num)
  obtain ⟨δ₀, hδ₀, hδ₀1, hδ₀2⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < δ / 2 ∧ max ‖lv.S‖ (1 / 8) + δ₀ < 1 := by
    refine ⟨min (δ / 4) ((1 - max ‖lv.S‖ (1 / 8)) / 2), lt_min (by linarith) (by linarith), ?_, ?_⟩
    · have := min_le_left (δ / 4) ((1 - max ‖lv.S‖ (1 / 8)) / 2)
      linarith
    · have := min_le_right (δ / 4) ((1 - max ‖lv.S‖ (1 / 8)) / 2)
      linarith
  -- the space `D` and the array
  obtain ⟨c₀, hc₀, hcoeff⟩ := exists_coeff lv.lev
  have hdc : (0 : ℝ) ≤ lv.d * c₀ := mul_nonneg (Nat.cast_nonneg _) hc₀
  obtain ⟨t, ht0, ht1, ht2, ht3, ht4⟩ := exists_size hδ₀ hdc
  obtain ⟨D, _, _, _, z, u, hz, hzt⟩ := exists_module lv.lev.pos ht0 ht1
  obtain ⟨a⟩ := exists_arr (φ := φ) (s := s) lv.lev hz hb ht hϱ
  -- the norm of `E'`
  obtain ⟨κ, lam, hκ, hlam, k1, k2, k3, k4⟩ := exists_lam_pair (n := Fintype.card (Om P')) (m := Fintype.card P')
    (M := 1 / ε) (η := ε / 2) (by positivity) (by positivity)
    (norm_nonneg (a.Φ : (PiLp 2 fun _ : a.K => D) →L[ℂ] YSp A lv.E a.K₀ D))
    (norm_nonneg (a.Φ.symm : YSp A lv.E a.K₀ D →L[ℂ] PiLp 2 fun _ : a.K => D))
  -- the space for the blocks
  have hCC0 : 0 ≤ cst₁ a.Φ lam P' * cst₂ a.Φ lam P' := mul_nonneg (cst₁_nonneg a.Φ) (cst₂_nonneg a.Φ)
  obtain ⟨θ, hθ, hθ1, -, hθ2, -⟩ := exists_size hδ₀ hCC0
  have hc : (0 : ℝ) ≤ lv.d * (lv.d * c₀) := mul_nonneg (Nat.cast_nonneg _) hdc
  have hnum1 : cst₁ a.Φ lam P' * cst₂ a.Φ lam P' * θ + t ≤ δ₀ := by linarith
  have hnum2 : cst₁ a.Φ lam P' * cst₂ a.Φ lam P' * θ + lv.d * c₀ * t ≤ δ₀ := by linarith
  have hnum3 : δ₀ < δ := by linarith
  have hnum4 : 2 * δ₀ < δ := by linarith
  have hct : (0 : ℝ) ≤ lv.d * c₀ * t := mul_nonneg hdc ht0.le
  have hco : ∀ G ∈ lv.lev.WW 2, ∃ g : Om P → ℂ[X], (∀ p, X ^ 2 ∣ g p) ∧ (∀ p, wt (g p) ≤ lv.d * (lv.d * c₀)) ∧
      G = ∑ p, aeval lv.S (g p) * lv.lev.pr p ∧ ∀ p, ‖aeval z (g p)‖ ≤ lv.d * c₀ * t := fun G hG => by
    obtain ⟨g, g1, g2, g3, g4⟩ := hcoeff G hG
    exact ⟨g, g1, g2, g3, g4 ht0.le ht1.le hzt⟩
  have hfd : Module.finrank ℂ D = lv.d := by rw [hz.finrank, Fintype.card_unit, one_mul]
  obtain ⟨p₀⟩ : Nonempty (Om P') := ⟨⟨(⊤, ⊥), fun h => bot_ne_top (le_antisymm bot_le h)⟩⟩
  obtain ⟨b⟩ := exists_blk a.K hz hc hzt hθ hθ1 hε hJ hSc h0S hS8 hXi
  have hdim : lv.d < b.m := by
    have g1 := b.dim
    have g2 := lv.lev.pos
    omega
  have ha := (part_a a hlam b.orth ht0.le b.Z₀_e b.e_Z₀ b.norm_Z₀ hzt b.e_r b.near).trans hnum1
  have hn := norm_lt_one a hlam b.orth hS8 b.ortho b.e_r b.mem hδ₀2 ha
  obtain ⟨C, hC, hb'⟩ := part_b'' a hlam b hn hct ht4 hδ₀ hnum2 hco
  have hc' := part_c a hlam b.orth b.lev hn
  exact ⟨{ E := GSp a.row a.col a.Φ b.e lam, S := lft a.row a.col a.Φ b.e hlam b.W,
            v := fun p => gl a.row a.col a.Φ b.e hlam (sg p (b.w ())), d := b.m,
            lev := lft_level a.Φ hlam b.lev hn }, VV a.Φ hlam b.orth a.not_le, Om P' × b.κ, inferInstance,
    rb a.row a.col a.Φ b.e hlam b.r, fun q => b.ν q.2, hdim, orthonormal_rb a.Φ hlam b.ortho b.e_r,
    iadj_VV_rb a hlam b.orth b.e_r, fun q => b.mem q.2,
    fun ξ hξ => (b.sub ξ hξ).elim fun k hk => ⟨(p₀, k), hk⟩, lt_of_le_of_lt ha hnum3,
    ⟨C, hC, fun G hG => (hb' G hG).imp fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1,
      lt_of_le_of_lt hq.2.2.2.2 hnum4⟩⟩, hc',
    fun hX => part_d' a hlam b.orth b.lev hn hε hκ k1 k2 k3 k4 (b.reach hX)⟩

end FinInv.CompLat
