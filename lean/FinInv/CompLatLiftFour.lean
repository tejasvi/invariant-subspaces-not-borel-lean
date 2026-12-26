import FinInv.CompLatLiftArr

/-!
# Successive lifts

The notation is that of `FinInv/CompLatLiftArr.lean`. These are the first steps in the proof of Proposition 3.4 of T. S.
Tomar, "Compact lattices of invariant subspaces", version 3. According to the paper, the construction for Lemma 3.1 and
the form of the four maps are those of W. Yuan and Z. Ren (Hexagon 2612.04896, Lemmas 3.3 and 3.2); graphs were first
used for this purpose by Lomonosov and Nazarov.

* `exists_arr_lab`: **Lemma 3.1** with part (b), on the rows and columns that occur.
* `addFree`: the orthogonal sum of an array and of copies of `D` in the block with the index `(⊤, ⊥)`; `sub_addFree`.
* `jV`: the identification of `D^(A × Ω(P))` with `E^A`. `jF`: the inclusion of the free copies.
* `exists_lifts`: let `j_0, j_1, …` be typed maps into `Y`, and let `I_0 ⊆ I_1 ⊆ …`, `J_0 ⊆ J_1 ⊆ …` be sets of labels
  such that the rows and columns of the array belong to `I_0` and `J_0`, and for `l < n`, `S ∈ 𝔉`, `i ∈ I_l`,
  `c ∈ J_l` there is a pair `(a, b) ∈ S` with `i ≰ b`, `a ≰ c`, `a ∈ I_{l+1}`, `b ∈ J_{l+1}`. Then Lemma 3.2 can be
  applied successively to `j_0, …, j_{n-1}`: there is one larger array for which the compressions of the operators in
  Lemma 3.2 almost map the ranges of `j_0, …, j_{n-1}` into themselves.
* `jj4`, `exists_four`: the four maps `x ↦ x`, `x ↦ Ψ x`, `x ↦ x + Ψ x` and `x ↦ x + Ψ z x`, where `Ψ` maps `E^A` onto
  the free copies. In the paper the last map is `x ↦ x + Ψ (λ + z) x` with numbers `λ` that depend on the types.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 ISP.Base41 Classical

section Labels

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ}
  (h : IsLevel S v d) {z : D →L[ℂ] D} {u : Unit → D} (hz : IsLevel z u d) {φ : A → P' →o P} {s : Bool}
  (hb : ∀ α, φ α ⊥ = ⊥) (ht : ∀ α, φ α ⊤ = ⊤)

include hz hb ht in
/-- **Lemma 3.1**, with part (b): the rows that occur are not mapped to `⊥` by all `φ_α`, and the columns not to `⊤`.
The construction is that of `exists_arr`. -/
theorem exists_arr_lab {ϱ : ℝ} (hϱ : 0 < ϱ) : ∃ 𝔞 : Arr h z φ s ϱ, (∀ k, ∃ α, φ α (𝔞.row k) ≠ ⊥) ∧
    ∀ k, ∃ α, φ α (𝔞.col k) ≠ ⊤ := by
  set c₁ := ∑ p, ‖toD (z := z) (u := u) h p‖ with hc₁
  set c₂ := ∑ p, ‖ofD (S := S) (v := v) hz p‖ with hc₂
  have h1 : 0 ≤ c₁ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : 0 ≤ c₂ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set n : ℝ := (Fintype.card (Cpy₀ φ s) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set t : ℝ := ϱ / (n * (c₁ + c₂) + 1) with htd
  have h3 : 0 < n * (c₁ + c₂) + 1 := by positivity
  have ht0 : 0 < t := by positivity
  have h4 : t * (n * (c₁ + c₂) + 1) = ϱ := div_mul_cancel₀ _ h3.ne'
  have hbd : ∀ c, 0 ≤ c → c ≤ c₁ + c₂ → ∀ r : ℝ, 0 ≤ r → n * (t * (c * r)) ≤ ϱ * r := fun c hc hc' r hr => by
    have h5 : n * c ≤ n * (c₁ + c₂) + 1 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 ht0.le
    rw [h4] at h6
    calc n * (t * (c * r)) = t * (n * c) * r := by ring
      _ ≤ ϱ * r := mul_le_mul_of_nonneg_right h6 hr
  let Φ : PiLp 2 (fun _ : Cpy φ s => D) ≃ₗ[ℂ] YSp A E (Cpy₀ φ s) D := LinearMap.linearEquivOfInjective
    (phiL (S := S) (v := v) hz hb ht t) (phiL_injective h hz hb ht ht0.ne') (finrank_eq h hz hb ht)
  have hΦ : ∀ x, Φ x = phiL (S := S) (v := v) hz hb ht t x := fun x => rfl
  refine ⟨{ K := Cpy φ s, ty := fun k => k.1.1, row := fun k => k.1.2.1, col := fun k => k.1.2.2,
            not_le := fun k h5 => k.2.2 (k.2.1.mono ((φ k.1.1.1).monotone h5)),
            K₀ := Cpy₀ φ s, ty₀ := fun k => k.1.1.1, Φ := Φ.toContinuousLinearEquiv,
            act_fst := fun g x α => ?_, act_snd := fun g x k => ?_, lower := fun y L => ?_, upper := fun y L => ?_ },
    fun k => ⟨k.1.1.1, fun h5 => not_sel_bot s k.1.1.2 (h5 ▸ k.2.1)⟩,
    fun k => ⟨k.1.1.1, fun h5 => k.2.2 (h5.symm ▸ sel_top s k.1.1.2)⟩⟩
  · change (phiL (S := S) (v := v) hz hb ht t _).fst α = ∑ p, aeval S (g (α, p)) (h.pr p
      ((phiL (S := S) (v := v) hz hb ht t x).fst α))
    rw [phiL_fst, phiL_fst]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h5 := vv_act (t := t) hb (fun τ => aeval z (g τ)) (WithLp.ofLp x) (org φ s hb ht (α, p))
    rw [vv_top_bot hb rfl rfl, vv_top_bot hb rfl rfl] at h5
    rw [map_sum, Finset.sum_eq_single p]
    · rw [pr_ofD h hz, ite_eq_left rfl, ← ofD_aeval h hz]
      exact congrArg _ h5
    · intro q _ hq
      rw [pr_ofD h hz, ite_eq_right hq]
    · exact fun h6 => absurd (Finset.mem_univ p) h6
  · exact vv_act (t := t) hb (fun τ => aeval z (g τ)) (WithLp.ofLp x) k.1
  · obtain ⟨x, h5, h6⟩ := exists_lower (φ := φ) (s := s) h hz hb ht ht0 y L
    exact ⟨x, h5, h6.trans (hbd c₁ h1 (by linarith) _ (norm_nonneg _))⟩
  · obtain ⟨w, h5, h6⟩ := exists_upper (φ := φ) (s := s) h hz hb ht ht0 y L
    exact ⟨w, h5, h6.trans (hbd c₂ h2 (by linarith) _ (norm_nonneg _))⟩

end Labels

section Lifts

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] {S : E →L[ℂ] E} {v : Om P → E} {d : ℕ}
  {h : IsLevel S v d} {z : D →L[ℂ] D} {φ : A → P' →o P} {s : Bool} {ϱ : ℝ}

/-! ### Free copies -/

section Free

variable (𝔞 : Arr h z φ s ϱ) {M : Type} [Fintype M]

/-- The coordinates of the sum with free copies. -/
noncomputable def freeΦ (M : Type) [Fintype M] : (PiLp 2 fun _ : 𝔞.K ⊕ M => D) ≃ₗ[ℂ] YSp A E (𝔞.K₀ ⊕ M) D where
  toFun x := WithLp.toLp 2 ((𝔞.Φ (WithLp.toLp 2 fun k => x (.inl k))).fst, WithLp.toLp 2
    (Sum.elim (fun k => (𝔞.Φ (WithLp.toLp 2 fun k => x (.inl k))).snd k) fun m => x (.inr m)))
  map_add' x y := by
    have h1 := map_add 𝔞.Φ (WithLp.toLp 2 fun k => x (.inl k)) (WithLp.toLp 2 fun k => y (.inl k))
    refine congrArg (WithLp.toLp 2) (Prod.ext (congrArg (fun w : YSp A E 𝔞.K₀ D => w.fst) h1) (piLp_ext fun k => ?_))
    rcases k with k | k
    · exact congrArg (fun w : YSp A E 𝔞.K₀ D => w.snd k) h1
    · rfl
  map_smul' c x := by
    have h1 := map_smul 𝔞.Φ c (WithLp.toLp 2 fun k => x (.inl k))
    refine congrArg (WithLp.toLp 2) (Prod.ext (congrArg (fun w : YSp A E 𝔞.K₀ D => w.fst) h1) (piLp_ext fun k => ?_))
    rcases k with k | k
    · exact congrArg (fun w : YSp A E 𝔞.K₀ D => w.snd k) h1
    · rfl
  invFun y := WithLp.toLp 2 (Sum.elim
    (fun k => 𝔞.Φ.symm (WithLp.toLp 2 (y.fst, WithLp.toLp 2 fun k => y.snd (.inl k))) k) fun m => y.snd (.inr m))
  left_inv x := by
    refine piLp_ext fun k => ?_
    rcases k with k | k
    · exact congrArg (fun w : PiLp 2 fun _ : 𝔞.K => D => w k)
        (𝔞.Φ.symm_apply_apply (WithLp.toLp 2 fun k => x (.inl k)))
    · rfl
  right_inv y := by
    have h1 := 𝔞.Φ.apply_symm_apply (WithLp.toLp 2 (y.fst, WithLp.toLp 2 fun k => y.snd (.inl k)))
    refine congrArg (WithLp.toLp 2) (Prod.ext (congrArg (fun w : YSp A E 𝔞.K₀ D => w.fst) h1) (piLp_ext fun k => ?_))
    rcases k with k | k
    · exact congrArg (fun w : YSp A E 𝔞.K₀ D => w.snd k) h1
    · rfl

/-- The vectors without free part. -/
theorem freeΦ_inl (x : PiLp 2 fun _ : 𝔞.K => D) :
    freeΦ 𝔞 M (WithLp.toLp 2 (Sum.elim (fun k => x k) fun _ => 0)) = yInc A E 𝔞.K₀ D M (𝔞.Φ x) := rfl

theorem iadj_freeΦ (x : PiLp 2 fun _ : 𝔞.K ⊕ M => D) :
    iadj (yInc A E 𝔞.K₀ D M) (freeΦ 𝔞 M x) = 𝔞.Φ (WithLp.toLp 2 fun k => x (.inl k)) := iadj_yInc _

/-- **The sum of an array and of free copies** with the index `(⊤, ⊥)`. -/
noncomputable def addFree [Nontrivial P'] (tyM : M → A × Om P) : Arr h z φ s ϱ where
  K := 𝔞.K ⊕ M
  ty := Sum.elim 𝔞.ty tyM
  row := Sum.elim 𝔞.row fun _ => ⊤
  col := Sum.elim 𝔞.col fun _ => ⊥
  not_le := by
    rintro (k | k)
    · exact 𝔞.not_le k
    · exact fun h1 => bot_ne_top (le_antisymm bot_le h1)
  K₀ := 𝔞.K₀ ⊕ M
  ty₀ := Sum.elim 𝔞.ty₀ tyM
  Φ := (freeΦ 𝔞 M).toContinuousLinearEquiv
  act_fst g x α := 𝔞.act_fst g (WithLp.toLp 2 fun k => x (.inl k)) α
  act_snd g x k := by
    rcases k with k | k
    · exact 𝔞.act_snd g (WithLp.toLp 2 fun k => x (.inl k)) k
    · rfl
  lower y L := by
    obtain ⟨x, h1, h2⟩ := 𝔞.lower y L
    refine ⟨WithLp.toLp 2 (Sum.elim (fun k => x k) fun _ => 0), ?_, ?_⟩
    · rintro (k | k) hk
      · exact h1 k hk
      · rfl
    · have h7 : (WithLp.toLp 2 (WithLp.toLp 2 fun α => selProj h s (φ α L) (y α), 0) : YSp A E (𝔞.K₀ ⊕ M) D) =
          yInc A E 𝔞.K₀ D M (WithLp.toLp 2 (WithLp.toLp 2 fun α => selProj h s (φ α L) (y α), 0)) := by
        refine congrArg (WithLp.toLp 2) (Prod.ext rfl (piLp_ext fun k => ?_))
        rcases k with k | k <;> rfl
      change ‖freeΦ 𝔞 M _ - _‖ ≤ _
      rw [freeΦ_inl, h7, ← map_sub, (yInc A E 𝔞.K₀ D M).norm_map]
      exact h2
  upper y L := by
    obtain ⟨w, h1, h2⟩ := 𝔞.upper y L
    refine ⟨yInc A E 𝔞.K₀ D M w, fun x hx => ?_, ?_⟩
    · change inner ℂ _ (freeΦ 𝔞 M x) = 0
      rw [← inner_iadj, iadj_freeΦ]
      exact h1 _ fun k hk => hx (.inl k) hk
    · have h7 : (WithLp.toLp 2 (WithLp.toLp 2 fun α => y α - selProj h s (φ α L) (y α), 0) :
          YSp A E (𝔞.K₀ ⊕ M) D) =
          yInc A E 𝔞.K₀ D M (WithLp.toLp 2 (WithLp.toLp 2 fun α => y α - selProj h s (φ α L) (y α), 0)) := by
        refine congrArg (WithLp.toLp 2) (Prod.ext rfl (piLp_ext fun k => ?_))
        rcases k with k | k <;> rfl
      rw [h7, ← map_sub, (yInc A E 𝔞.K₀ D M).norm_map]
      exact h2

theorem sub_addFree [Nontrivial P'] (tyM : M → A × Om P) : Sub 𝔞 (addFree 𝔞 tyM) (yInc A E 𝔞.K₀ D M) where
  lower Q x hx := by
    refine ⟨WithLp.toLp 2 (Sum.elim (fun k => x k) fun _ => 0), ?_, freeΦ_inl 𝔞 x⟩
    rintro (k | k) hk
    · exact hx k hk
    · rfl
  upper Q x hx := ⟨WithLp.toLp 2 fun k => x (.inl k), fun k hk => hx (.inl k) hk, iadj_freeΦ 𝔞 x⟩
  act g y := by
    refine congrArg (WithLp.toLp 2) (Prod.ext rfl (piLp_ext fun k => ?_))
    rcases k with k | k
    · rfl
    · exact (map_zero _).symm
  base y := by
    refine congrArg (WithLp.toLp 2) (Prod.ext rfl (piLp_ext fun k => ?_))
    rcases k with k | k <;> rfl

end Free

/-! ### Typed maps -/

section Maps

variable {K₀ M : Type} [Fintype K₀] [Fintype M]

/-- The inclusion of the free copies. -/
noncomputable def jF (A E K₀ D M : Type) [Fintype A] [Fintype K₀] [Fintype M] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup D] [InnerProductSpace ℂ D] : (M → D) →ₗ[ℂ] YSp A E (K₀ ⊕ M) D where
  toFun x := WithLp.toLp 2 (0, WithLp.toLp 2 (Sum.elim (fun _ => 0) x))
  map_add' x y := by
    refine congrArg (WithLp.toLp 2) (Prod.ext (add_zero _).symm (piLp_ext fun k => ?_))
    rcases k with k | k
    · exact (add_zero (0 : D)).symm
    · rfl
  map_smul' c x := by
    refine congrArg (WithLp.toLp 2) (Prod.ext (smul_zero _).symm (piLp_ext fun k => ?_))
    rcases k with k | k
    · exact (smul_zero c).symm
    · rfl

theorem typed_jF (ty₀ : K₀ → A × Om P) (tyM : M → A × Om P) :
    Typed h z (Sum.elim ty₀ tyM) tyM (jF A E K₀ D M) := fun g x => by
  refine congrArg (WithLp.toLp 2) (Prod.ext (piLp_ext fun α => ?_) (piLp_ext fun k => ?_))
  · change (0 : E) = ∑ p, aeval S (g (α, p)) (h.pr p 0)
    simp only [map_zero, Finset.sum_const_zero]
  · rcases k with k | k
    · exact (map_zero _).symm
    · rfl

theorem Typed.add {ty₀ : K₀ → A × Om P} {tyM : M → A × Om P} {j j' : (M → D) →ₗ[ℂ] YSp A E K₀ D}
    (h1 : Typed h z ty₀ tyM j) (h2 : Typed h z ty₀ tyM j') : Typed h z ty₀ tyM (j + j') := fun g x => by
  rw [LinearMap.add_apply, h1, h2, LinearMap.add_apply, map_add]

/-- The operator `z` on all copies. -/
noncomputable def zM (z : D →L[ℂ] D) (M : Type) : (M → D) →ₗ[ℂ] (M → D) where
  toFun x m := z (x m)
  map_add' x y := funext fun m => map_add z (x m) (y m)
  map_smul' c x := funext fun m => map_smul z c (x m)

theorem Typed.comp_zM {ty₀ : K₀ → A × Om P} {tyM : M → A × Om P} {j : (M → D) →ₗ[ℂ] YSp A E K₀ D}
    (h1 : Typed h z ty₀ tyM j) : Typed h z ty₀ tyM (j ∘ₗ zM z M) := fun g x => by
  have h2 : zM z M (fun m => aeval z (g (tyM m)) (x m)) = fun m => aeval z (g (tyM m)) (zM z M x m) := by
    refine funext fun m => ?_
    change z (aeval z (g (tyM m)) (x m)) = aeval z (g (tyM m)) (z (x m))
    have h3 : aeval z (X * g (tyM m)) (x m) = aeval z (g (tyM m) * X) (x m) := by rw [mul_comm]
    rwa [aeval_mul_apply, aeval_mul_apply, aeval_X] at h3
  rw [LinearMap.comp_apply, h2, h1]
  rfl

variable {u : Unit → D} (hz : IsLevel z u d)

/-- The identification of `D^(A × Ω(P))` with `E^A`. -/
noncomputable def jV (S : E →L[ℂ] E) (v : Om P → E) (hz : IsLevel z u d) (A K₀ : Type) [Fintype A] [Fintype K₀] :
    (A × Om P → D) →ₗ[ℂ] YSp A E K₀ D where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 fun α => ∑ p, ofD (S := S) (v := v) hz p (x (α, p)), 0)
  map_add' x y := by
    refine congrArg (WithLp.toLp 2) (Prod.ext (piLp_ext fun α => ?_) (add_zero _).symm)
    change ∑ p, ofD (S := S) (v := v) hz p (x (α, p) + y (α, p)) =
      ∑ p, ofD (S := S) (v := v) hz p (x (α, p)) + ∑ p, ofD (S := S) (v := v) hz p (y (α, p))
    simp only [map_add, Finset.sum_add_distrib]
  map_smul' c x := by
    refine congrArg (WithLp.toLp 2) (Prod.ext (piLp_ext fun α => ?_) (smul_zero _).symm)
    change ∑ p, ofD (S := S) (v := v) hz p (c • x (α, p)) = c • ∑ p, ofD (S := S) (v := v) hz p (x (α, p))
    simp only [map_smul, Finset.smul_sum]

theorem typed_jV (h : IsLevel S v d) (ty₀ : K₀ → A × Om P) : Typed h z ty₀ id (jV S v hz A K₀) := fun g x => by
  refine congrArg (WithLp.toLp 2) (Prod.ext (piLp_ext fun α => ?_) (piLp_ext fun k => (map_zero _).symm))
  change ∑ p, ofD (S := S) (v := v) hz p (aeval z (g (α, p)) (x (α, p))) =
    ∑ p, aeval S (g (α, p)) (h.pr p (∑ q, ofD (S := S) (v := v) hz q (x (α, q))))
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum, Finset.sum_eq_single p]
  · rw [pr_ofD h hz, ite_eq_left rfl, ofD_aeval h hz]
  · intro q _ hq
    rw [pr_ofD h hz, ite_eq_right hq]
  · exact fun h6 => absurd (Finset.mem_univ p) h6

end Maps

/-! ### Successive lifts -/

theorem cpU_comp {Y Y' Y'' : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    [NormedAddCommGroup Y'] [InnerProductSpace ℂ Y'] [FiniteDimensional ℂ Y'] [NormedAddCommGroup Y'']
    [InnerProductSpace ℂ Y''] [FiniteDimensional ℂ Y''] (U : Y →ₗᵢ[ℂ] Y') (U' : Y' →ₗᵢ[ℂ] Y'') (B : Y'' →L[ℂ] Y'')
    (y : Y) : cpU (U'.comp U) B y = cpU U (cpU U' B) y := by
  rw [cpU_apply, cpU_apply, cpU_apply, iadj_comp]
  rfl

theorem Sub.refl (𝔞 : Arr h z φ s ϱ) : Sub 𝔞 𝔞 LinearIsometry.id where
  lower _ x hx := ⟨x, hx, rfl⟩
  upper _ x hx := ⟨x, hx, ext_inner_left ℂ fun _ => inner_iadj _ _ _⟩
  act _ _ := rfl
  base _ := rfl

/-- **Successive applications of Lemma 3.2.** -/
theorem exists_lifts (𝔞 : Arr h z φ s ϱ) (hK : Nonempty 𝔞.K) {M : Type} [Fintype M] {tyM : M → A × Om P}
    {j : ℕ → (M → D) →ₗ[ℂ] YSp A E 𝔞.K₀ D} (hj : ∀ l, Typed h z 𝔞.ty₀ tyM (j l)) {I J : ℕ → Set P'}
    (hrow : ∀ k, 𝔞.row k ∈ I 0) (hcol : ∀ k, 𝔞.col k ∈ J 0) (hI : ∀ l, I l ⊆ I (l + 1)) (hJ : ∀ l, J l ⊆ J (l + 1))
    {𝔉 : Set (Set (P' × P'))} (h𝔉 : 𝔉.Nonempty) {δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    (hw : ∀ l < n, ∀ T ∈ 𝔉, ∀ i ∈ I l, ∀ c ∈ J l,
      ∃ p ∈ T, ¬ i ≤ p.2 ∧ ¬ p.1 ≤ c ∧ p.1 ∈ I (l + 1) ∧ p.2 ∈ J (l + 1)) :
    ∃ (𝔟 : Arr h z φ s ϱ) (U : YSp A E 𝔞.K₀ D →ₗᵢ[ℂ] YSp A E 𝔟.K₀ D), Sub 𝔞 𝔟 U ∧ Nonempty 𝔟.K ∧
      (∀ k, 𝔟.row k ∈ I n) ∧ (∀ k, 𝔟.col k ∈ J n) ∧ ∀ T ∈ 𝔉, ∀ B, ‖B‖ ≤ 1 → (∀ p ∈ T, MapsLU 𝔟 B p.1 p.2) →
        ∀ l < n, ∀ x : M → D, ∃ x', ‖cpU U B (j l x) - j l x'‖ ≤ δ * ‖x‖ := by
  induction n with
  | zero => exact ⟨𝔞, _, Sub.refl 𝔞, hK, hrow, hcol, fun _ _ _ _ _ l hl => absurd hl (Nat.not_lt_zero l)⟩
  | succ n ih =>
    obtain ⟨𝔟, U, h1, h2, h3, h4, h5⟩ := ih fun l hl => hw l (hl.trans (Nat.lt_succ_self n))
    obtain ⟨𝔠, U', a1, a2, a3, a4, a5⟩ := exists_lift_arr 𝔟 h2 (h1.typed (hj n)) h3 h4 (hI n) (hJ n) h𝔉
      (hw n (Nat.lt_succ_self n)) hδ
    refine ⟨𝔠, U'.comp U, h1.trans a1, a2, a3, a4, fun T hT B hB hmaps l hl x => ?_⟩
    simp only [cpU_comp]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl' | rfl
    · exact h5 T hT _ (norm_cpU_le U' hB) (fun p hp => a1.mapsLU (hmaps p hp)) l hl' x
    · obtain ⟨x', hx'⟩ := a5 T hT B hB hmaps x
      refine ⟨x', ?_⟩
      have e1 : cpU U (cpU U' B) (j l x) - j l x' = iadj U (cpU U' B (U (j l x)) - U (j l x')) := by
        rw [map_sub, iadj_apply, cpU_apply U]
      rw [e1]
      exact (norm_iadj_le U _).trans hx'

/-! ### The four maps -/

variable {u : Unit → D} (hz : IsLevel z u d)

/-- The four maps, on the sum of an array and of free copies `D^(A × Ω(P))`. -/
noncomputable def jj4 (S : E →L[ℂ] E) (v : Om P → E) (hz : IsLevel z u d) (A K₀ : Type) [Fintype A] [Fintype K₀] :
    ℕ → (A × Om P → D) →ₗ[ℂ] YSp A E (K₀ ⊕ (A × Om P)) D
  | 0 => jV S v hz A _
  | 1 => jF A E K₀ D _
  | 2 => jV S v hz A _ + jF A E K₀ D _
  | _ => jV S v hz A _ + jF A E K₀ D _ ∘ₗ zM z _

theorem typed_jj4 (h : IsLevel S v d) {K₀ : Type} [Fintype K₀] (ty₀ : K₀ → A × Om P) :
    ∀ l, Typed h z (Sum.elim ty₀ id) id (jj4 S v hz A K₀ l)
  | 0 => typed_jV hz h _
  | 1 => typed_jF _ _
  | 2 => (typed_jV hz h _).add (typed_jF _ _)
  | _ + 3 => (typed_jV hz h _).add (typed_jF _ _).comp_zM

/-- **The array with the four lifts.** The labels of the given array belong to `I 0` and `J 0`. -/
theorem exists_four [Nontrivial P'] (𝔞 : Arr h z φ s ϱ) (hK : Nonempty 𝔞.K) {I J : ℕ → Set P'}
    (hrow : ∀ k, 𝔞.row k ∈ I 0) (hcol : ∀ k, 𝔞.col k ∈ J 0) (htop : ⊤ ∈ I 0) (hbot : ⊥ ∈ J 0)
    (hI : ∀ l, I l ⊆ I (l + 1)) (hJ : ∀ l, J l ⊆ J (l + 1)) {𝔉 : Set (Set (P' × P'))} (h𝔉 : 𝔉.Nonempty)
    (hw : ∀ l < 4, ∀ T ∈ 𝔉, ∀ i ∈ I l, ∀ c ∈ J l,
      ∃ p ∈ T, ¬ i ≤ p.2 ∧ ¬ p.1 ≤ c ∧ p.1 ∈ I (l + 1) ∧ p.2 ∈ J (l + 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (𝔟 : Arr h z φ s ϱ) (U : YSp A E (𝔞.K₀ ⊕ (A × Om P)) D →ₗᵢ[ℂ] YSp A E 𝔟.K₀ D),
      Sub (addFree 𝔞 (id : A × Om P → A × Om P)) 𝔟 U ∧ ∀ T ∈ 𝔉, ∀ B, ‖B‖ ≤ 1 → (∀ p ∈ T, MapsLU 𝔟 B p.1 p.2) →
        ∀ l < 4, ∀ x : A × Om P → D, ∃ x', ‖cpU U B (jj4 S v hz A 𝔞.K₀ l x) - jj4 S v hz A 𝔞.K₀ l x'‖ ≤ δ * ‖x‖ := by
  obtain ⟨𝔟, U, h1, -, -, -, h2⟩ := exists_lifts (addFree 𝔞 (id : A × Om P → A × Om P)) ⟨.inl hK.some⟩
    (tyM := id) (typed_jj4 hz h 𝔞.ty₀) (I := I) (J := J) (by
      rintro (k | k)
      · exact hrow k
      · exact htop) (by
      rintro (k | k)
      · exact hcol k
      · exact hbot) hI hJ h𝔉 hδ 4 hw
  exact ⟨𝔟, U, h1, h2⟩

end Lifts

end FinInv.CompLat
