import FinInv.CompLatForceD

/-!
# One step of the construction, with part (c) for families of vectors

The step `next3` (`FinInv/CompLatForceD.lean`) gives an isometry `V` of the orthogonal sum of copies of `E` into `E'`.
Its part (c) says for a constant family `x` that `V (p_{φ_i(L)} x)_i` is close to the lower space of `L`, and that
`V (x - p_{φ_i(L)} x)_i` is almost orthogonal to the upper space of `L`. Here the same is proved for all families
`f = (f_i)`, for the same `V` and the same level (`PF`). This is not stated in T. S. Tomar, "Compact lattices of
invariant subspaces", but the construction there gives it: the two estimates of the array (`Arr.lower`, `Arr.upper`)
hold for arbitrary vectors of `E^A`. It implies part (c) of Proposition 3.1 of T. S. Tomar, "Operators with a prescribed
space of invariant subspaces" (`fam_level` in `FinInv/SpaceCopies.lean`).

* `norm_sum_jj_le`: the two summands `jj σ` are orthogonal, so the errors for `σ = false, true` add in square.
* `part_f`: part (c) for families, as `part_c` in `FinInv/CompLatParts.lean`.
* `next_forced_fam`: the statement and the proof of `next_forced` (`FinInv/CompLatForceC.lean`), with this conclusion
  in addition. It must be repeated, since `next_forced` only asserts that some `V` exists.
* `next4`: the assertions of `next3` with this conclusion in addition.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 FinInv.ContLat ISP.Base41 Classical

/-- Part (c) for families. -/
def PF {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P'] [Fintype A]
    (lv : Lv (Om P)) (φ : A → P' →o P) (s : Bool) (ϱ : ℝ) (L₁ : Lv (Om P'))
    (V : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] L₁.E) : Prop :=
  ∀ (f : PiLp 2 fun _ : Bool × A => lv.E) (L : P'), (∃ y ∈ bl L₁.lev (Sel false L),
      ‖V (WithLp.toLp 2 fun i => selProj lv.lev s (φ i.2 L) (f i)) - y‖ ≤ ϱ * ‖f‖) ∧
    ∃ y, (∀ g ∈ bl L₁.lev (Sel true L), inner ℂ y g = 0) ∧
      ‖V (WithLp.toLp 2 fun i => f i - selProj lv.lev s (φ i.2 L) (f i)) - y‖ ≤ ϱ * ‖f‖

section Families

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] {E D F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ} {h : IsLevel S v d}
  {z : D →L[ℂ] D} {φ : A → P' →o P} {s : Bool} {ϱ : ℝ} (a : Arr h z φ s ϱ)
  {e : Bool → (PiLp 2 fun _ : a.K => D) →ₗᵢ[ℂ] F} {lam : Bool → ℝ} (hlam : ∀ σ, lam σ ≠ 0)
  (horth : ∀ x y, inner ℂ (e false x) (e true y) = 0) {W : F →L[ℂ] F} {w : Unit → F} {m : ℕ} (hW : IsLevel W w m)
  (hn : ‖lft a.row a.col a.Φ e hlam W‖ < 1)

/-- The components of `f` with the index `σ`. -/
def fam (f : PiLp 2 fun _ : Bool × A => E) (σ : Bool) : PiLp 2 fun _ : A => E := WithLp.toLp 2 fun α => f (σ, α)

/-- **The errors add in square.** -/
theorem norm_sum_jj_le {c : ℝ} (hc : 0 ≤ c) (f : PiLp 2 fun _ : Bool × A => E) (u : Bool → YSp A E a.K₀ D)
    (hu : ∀ σ, ‖u σ‖ ≤ c * ‖fam f σ‖) : ‖∑ σ, jj a.Φ hlam horth a.not_le σ (u σ)‖ ≤ c * ‖f‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  have h1 : ‖∑ σ, jj a.Φ hlam horth a.not_le σ (u σ)‖ ^ 2 = ∑ σ, ‖u σ‖ ^ 2 := by
    rw [Fintype.sum_bool, Fintype.sum_bool, norm_add_sq (𝕜 := ℂ), LinearIsometry.norm_map, LinearIsometry.norm_map,
      inner_jj_jj, ite_eq_right (by decide), map_zero]
    ring
  have h2 : ‖f‖ ^ 2 = ∑ σ, ‖fam f σ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun σ _ => (PiLp.norm_sq_eq_of_L2 _ (fam f σ)).symm
  rw [h1, mul_pow, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hu σ) 2

/-- **Part (c) for families.** -/
theorem part_f (hϱ : 0 ≤ ϱ) (f : PiLp 2 fun _ : Bool × A => E) (L : P') :
    (∃ y ∈ bl (lft_level a.Φ hlam hW hn) (Sel false L),
      ‖VV a.Φ hlam horth a.not_le (WithLp.toLp 2 fun i => selProj h s (φ i.2 L) (f i)) - y‖ ≤ ϱ * ‖f‖) ∧
    ∃ y, (∀ g ∈ bl (lft_level a.Φ hlam hW hn) (Sel true L), inner ℂ y g = 0) ∧
      ‖VV a.Φ hlam horth a.not_le (WithLp.toLp 2 fun i => f i - selProj h s (φ i.2 L) (f i)) - y‖ ≤ ϱ * ‖f‖ := by
  constructor
  · choose x' h1 h2 using fun σ => a.lower (fam f σ) L
    refine ⟨∑ σ, jj a.Φ hlam horth a.not_le σ (a.Φ (x' σ)), Submodule.sum_mem _ fun σ _ =>
      jj_mem_lower a.Φ hlam horth a.not_le hW hn σ (h1 σ), ?_⟩
    rw [VV_apply, ← Finset.sum_sub_distrib]
    simp only [← map_sub]
    refine norm_sum_jj_le a hlam horth hϱ f _ fun σ => ?_
    rw [norm_sub_rev]
    exact h2 σ
  · choose y h1 h2 using fun σ => a.upper (fam f σ) L
    refine ⟨∑ σ, jj a.Φ hlam horth a.not_le σ (y σ), fun g hg => ?_, ?_⟩
    · rw [sum_inner]
      exact Finset.sum_eq_zero fun σ _ => inner_jj_upper a.Φ hlam horth a.not_le hW hn σ (h1 σ) hg
    · rw [VV_apply, ← Finset.sum_sub_distrib]
      simp only [← map_sub]
      refine norm_sum_jj_le a hlam horth hϱ f _ fun σ => ?_
      rw [norm_sub_rev]
      exact h2 σ

end Families

/-- **The step with the forced array** and with part (c) for families, without the additional summand. -/
theorem next_forced_fam :
  ∀ {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P'] [Fintype A]
    [Nonempty A] [Nontrivial P'] (lv : Lv (Om P)) (φ : A → P' →o P), (∀ α, φ α ⊥ = ⊥) → (∀ α, φ α ⊤ = ⊤) →
    ∀ (s : Bool) {ϱ δ ε : ℝ}, 0 < ϱ → 0 < δ → 0 < ε → ε < 1 →
    ∀ {Sig : Set ℂ}, SmallPoly Sig 0 → IsConnected Sig → (0 : ℂ) ∈ Sig → (∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) →
    ∀ Xi : Finset ℂ, (∀ ξ ∈ Xi, ξ ∈ Sig) →
    ∀ {I J : ℕ → Set P'} {𝔉 : Set (Set (P' × P'))}, Forcing φ I J 𝔉 →
    ∃ (lv' : Lv (Om P')) (V : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] lv'.E) (κ : Type) (_ : Fintype κ) (r : κ → lv'.E)
      (ν : κ → ℂ), lv.d < lv'.d ∧ Orthonormal ℂ r ∧ (∀ k, iadj V (r k) = 0) ∧ (∀ k, ν k ∈ Sig) ∧
      (∀ ξ ∈ Xi, ∃ k, ν k = ξ) ∧
      -- (a)
      ‖lv'.S - (cj V (bd fun _ => lv.S) + dgo r ν)‖ < δ ∧
      -- (b)
      (∃ C : ℝ, 0 < C ∧ ∀ G : Bool × A → lv.E →L[ℂ] lv.E, (∀ i, G i ∈ lv.lev.WW 2) →
        ∃ q : ℂ[X], X ^ 2 ∣ q ∧ wt q ≤ C ∧ (∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) ∧ aeval lv'.S q ∈ lv'.lev.WW 2 ∧
          ‖aeval lv'.S q - cj V (bd G)‖ < δ) ∧
      -- (c)
      (∀ (x : lv.E) (L : P'), (∃ y ∈ bl lv'.lev (Sel false L),
          ‖V (cp fun i => selProj lv.lev s (φ i.2 L) x) - y‖ ≤ ϱ * ‖x‖) ∧
        ∃ y, (∀ g ∈ bl lv'.lev (Sel true L), inner ℂ y g = 0) ∧
          ‖V (cp fun i => x - selProj lv.lev s (φ i.2 L) x) - y‖ ≤ ϱ * ‖x‖) ∧
      PF lv φ s ϱ lv' V ∧
      -- (d)
      (Xi = ∅ → ∃ μ : ℝ, 0 < μ ∧ ∀ (R : ℝ) (v w : lv.E) (x y : lv'.E), ‖x‖ ≤ 1 / ε → ‖y‖ ≤ 1 / ε →
        ‖x - V (cp fun _ => v)‖ ≤ R → ‖y - V (cp fun _ => w)‖ ≤ R →
        (∀ a : P', (∀ g ∈ bl lv'.lev (Sel false a), √2 * R + ε ≤ ‖V (cp fun _ => v) - g‖) ∨
          ∀ g, (∀ u ∈ bl lv'.lev (Sel true a), inner ℂ g u = 0) → √2 * R + ε ≤ ‖V (cp fun _ => w) - g‖) →
        ∃ G ∈ lv'.lev.WW 2, μ ≤ (inner ℂ y (G x)).re) ∧
      -- (g)
      ∃ ϖ : ℝ, 0 < ϖ ∧ PG lv ε lv' V 𝔉 ϖ := by
  intro P P' A _ _ _ _ _ _ _ _ _ lv φ hb ht s ϱ δ ε hϱ hδ hε hε1 Sig hJ hSc h0S hS8 Xi hXi I J 𝔉 hF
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
  obtain ⟨a, ha𝔉⟩ := exists_forced (φ := φ) (s := s) (h := lv.lev) hz hb ht hϱ hF (half_pos hε)
  obtain ⟨ϖ, hϖ, hg⟩ := exists_varpi a hε ha𝔉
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
  have hf' := part_f a hlam b.orth b.lev hn hϱ.le
  exact ⟨{ E := GSp a.row a.col a.Φ b.e lam, S := lft a.row a.col a.Φ b.e hlam b.W,
            v := fun p => gl a.row a.col a.Φ b.e hlam (sg p (b.w ())), d := b.m,
            lev := lft_level a.Φ hlam b.lev hn }, VV a.Φ hlam b.orth a.not_le, Om P' × b.κ, inferInstance,
    rb a.row a.col a.Φ b.e hlam b.r, fun q => b.ν q.2, hdim, orthonormal_rb a.Φ hlam b.ortho b.e_r,
    iadj_VV_rb a hlam b.orth b.e_r, fun q => b.mem q.2,
    fun ξ hξ => (b.sub ξ hξ).elim fun k hk => ⟨(p₀, k), hk⟩, lt_of_le_of_lt ha hnum3,
    ⟨C, hC, fun G hG => (hb' G hG).imp fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1,
      lt_of_le_of_lt hq.2.2.2.2 hnum4⟩⟩, hc', hf',
    fun hX => part_d' a hlam b.orth b.lev hn hε hκ k1 k2 k3 k4 (b.reach hX), ϖ, hϖ,
    fun T hT B hB hBT => gl_forced a hlam b.orth b.lev hn (hg T hT) B hB hBT⟩

/-- **One step**: Proposition 4.6 (a) to (e) with the conclusion of Proposition 3.4 and with part (c) for families. -/
theorem next4 {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
    [Fintype A] [Nonempty A] [Nontrivial P'] (lv : Lv (Om P)) (φ : A → P' →o P) (hb : ∀ α, φ α ⊥ = ⊥)
    (ht : ∀ α, φ α ⊤ = ⊤) (s : Bool) {ϱ δ ε : ℝ} (hϱ : 0 < ϱ) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε < 1) {Sig : Set ℂ}
    (hJ : SmallPoly Sig 0) (hSc : IsConnected Sig) (h0S : (0 : ℂ) ∈ Sig) (hS8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8)
    (Xi : Finset ℂ) (hXi : ∀ ξ ∈ Xi, ξ ∈ Sig) {I J : ℕ → Set P'} {𝔉 : Set (Set (P' × P'))} (hF : Forcing φ I J 𝔉) :
    ∃ (L : Lv (Om P')) (V : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] L.E) (κ : Type) (_ : Fintype κ) (r : κ → L.E)
      (ν : κ → ℂ), IsStep lv φ s ϱ δ ε Sig Xi L V κ r ν ∧ PF lv φ s ϱ L V ∧ ∃ ϖ : ℝ, 0 < ϖ ∧ PG lv ε L V 𝔉 ϖ := by
  obtain ⟨L, V, κ, i, r, ν, a0, a1, a2, a3, a4, a5, ⟨C, hC, a6⟩, a7, af, a8, ϖ, hϖ, ag⟩ :=
    next_forced_fam lv φ hb ht s hϱ (half_pos hδ) hε hε1 hJ hSc h0S hS8 Xi hXi hF
  obtain ⟨μ, hμ, a9⟩ : ∃ μ : ℝ, 0 < μ ∧ (Xi = ∅ → PD lv ε L V μ) := by
    by_cases hX : Xi = ∅
    · obtain ⟨μ, hμ, a9⟩ := a8 hX
      exact ⟨μ, hμ, fun _ => a9⟩
    · exact ⟨1, one_pos, fun h => absurd h hX⟩
  -- the additional summand
  obtain ⟨K, hK, hK'⟩ := exists_K L.lev
  have _ : Nonempty (Om P') := ⟨⟨(⊤, ⊥), fun h => bot_ne_top (le_antisymm bot_le h)⟩⟩
  obtain ⟨Kₑ, hKₑ, hKₑ'⟩ := comm_e L.lev (lt_of_le_of_lt lv.lev.pos a0)
  obtain ⟨t₁, t, u, ht₁, c1, ht0, hT, hn, n1, n2, n3, n4, n5⟩ := exists_numbers (S := L.S) L.v L.lev.norm hδ hC.le hK
    hKₑ (show 0 < μ * ε ^ 2 / 2 by positivity) hε
  have h' := Sn_level L.lev ht₁.ne' ht0 hn
  exact ⟨nl L h', nV lv L V h', κ, i, nr L h' r, ν, isStep_nl lv φ s hδ hε L V a0 a1 a2 a3 a4 a5 hC a6 a7 hμ a9 h' ht₁
    c1 ht0 hT hK' n1 n2 n3 n4 (hKₑ' h' ht₁ c1 ht0 hT n5), fun f L' => add_c L.lev h' ht0 (af f L'), ϖ, hϖ,
    pg_nl lv L V h' ht0 ag⟩

end FinInv.CompLat
