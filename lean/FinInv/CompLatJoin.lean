import FinInv.CompLatGlue
import FinInv.ContLatLift
import FinInv.ContLatSplitStep

/-!
# Joining many copies

Lemma 4.5 of T. S. Tomar, "Compact lattices of invariant subspaces", version 3. `D` is a space with a cyclic nilpotent
operator `z`, a level with one block. The polynomials that act on the copies of `D` are taken from the set
`Adm z c = {g : z² ∣ g, wt g ≤ c, ‖g(z)‖ ≤ 1/2}`.

* `Tree`, `exists_tree`: for every `n` there is a space `F` with more than `n` orthogonal copies `em i` of `D` and a
  cyclic nilpotent operator `W` on `F` that is close to an operator `Z` that acts on these copies as `z`. The
  polynomials in `W` can act on the copies almost like arbitrary given elements of `Adm z c`. The proof is by
  induction. In each step the joining of two copies (`exists_lift_high` in `FinInv/ContLatLift.lean`, for a level with
  one block) is applied to `F`; this is Lemma 4.4 of the paper. The number of the copies is doubled. The last joining
  is in `FinInv/CompLatNormal.lean`, the normal part in `FinInv/CompLatAppend.lean`. See the credits in
  `FinInv/SpecCompLatStep.lean`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 FinInv.ContLat ISP.Base41 Classical

section Emb

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {m : ℕ}

/-- The copy with the index `j`, as an isometry. -/
noncomputable def emL (j : Fin (m + 1)) : F →ₗᵢ[ℂ] Cop F m where
  toFun := emb j
  map_add' x y := Cop.ext fun k => by
    change (Pi.single j (x + y) : Fin (m + 1) → F) k = (Pi.single j x : Fin (m + 1) → F) k +
      (Pi.single j y : Fin (m + 1) → F) k
    rw [Pi.single_add]
    rfl
  map_smul' c x := Cop.ext fun k => by
    change (Pi.single j (c • x) : Fin (m + 1) → F) k = c • (Pi.single j x : Fin (m + 1) → F) k
    rw [Pi.single_smul]
    rfl
  norm_map' x := norm_emb j x

theorem emL_apply (j : Fin (m + 1)) (x : F) : emL j x = emb j x := rfl

theorem iadj_emL (j : Fin (m + 1)) (x : Cop F m) : iadj (emL j) x = x j := by
  refine ext_inner_left ℂ fun y => ?_
  rw [inner_iadj, emL_apply, ← inner_conj_symm, Cop.inner_emb, inner_conj_symm]

/-- The operator `diag (U, 0, …, 0, U')` in terms of the isometries. -/
theorem dl_eq (n : ℕ) (U U' : F →L[ℂ] F) :
    dl (n + 1) U U' = cj (emL (m := n + 1) 0) U + cj (emL (m := n + 1) (Fin.last (n + 1))) U' := by
  refine ContinuousLinearMap.ext fun x => Cop.ext fun k => ?_
  have h1 : (cj (emL (m := n + 1) 0) U + cj (emL (m := n + 1) (Fin.last (n + 1))) U') x k =
      (emb 0 (U (x 0)) : Cop F (n + 1)) k + (emb (Fin.last (n + 1)) (U' (x (Fin.last (n + 1)))) : Cop F (n + 1)) k := by
    rw [← iadj_emL (m := n + 1) 0 x, ← iadj_emL (m := n + 1) (Fin.last (n + 1)) x]
    rfl
  rw [h1]
  change (if k = 0 then U else if k = Fin.last (n + 1) then U' else 0) (x k) = _
  by_cases h0 : k = 0
  · rw [h0, ite_eq_left rfl, emb_self, emb_ne (last_ne_zero n).symm, add_zero]
  · by_cases h2 : k = Fin.last (n + 1)
    · rw [h2, ite_eq_right (last_ne_zero n), ite_eq_left rfl, emb_self, emb_ne (last_ne_zero n), zero_add]
    · rw [ite_eq_right h0, ite_eq_right h2, emb_ne h0, emb_ne h2, add_zero]
      rfl

end Emb

section Tree

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]

/-- The polynomials that act on the copies. -/
def Adm (z : D →L[ℂ] D) (c : ℝ) : Set ℂ[X] := {g | X ^ 2 ∣ g ∧ wt g ≤ c ∧ ‖aeval z g‖ ≤ 1 / 2}

theorem zero_mem_Adm (z : D →L[ℂ] D) {c : ℝ} (hc : 0 ≤ c) : (0 : ℂ[X]) ∈ Adm z c := by
  refine ⟨dvd_zero _, ?_, ?_⟩
  · rw [wt_eq (q := 0) (N := 1) (by simp)]
    simpa using hc
  · rw [map_zero, norm_zero]
    norm_num

/-- A space with many copies of `D` that are joined by a cyclic nilpotent operator. -/
structure Tree (z : D →L[ℂ] D) (c h ζ : ℝ) (n : ℕ) where
  /-- The space. -/
  F : Type
  [grp : NormedAddCommGroup F]
  [inn : InnerProductSpace ℂ F]
  [fin : FiniteDimensional ℂ F]
  /-- The operator. -/
  W : F →L[ℂ] F
  /-- The cyclic vector. -/
  w : Unit → F
  /-- The dimension. -/
  m : ℕ
  lev : IsLevel W w m
  /-- The operator that acts on the copies as `z`. -/
  Z : F →L[ℂ] F
  norm_Z : ‖Z‖ ≤ h
  near : ‖W - Z‖ ≤ ζ
  /-- The index set of the copies. -/
  ι : Type
  [fι : Fintype ι]
  lt_card : n < Fintype.card ι
  /-- The copies. -/
  em : ι → D →ₗᵢ[ℂ] F
  orth : ∀ i j x y, i ≠ j → inner ℂ (em i x) (em j y) = 0
  Z_em : ∀ i x, Z (em i x) = em i (z x)
  em_Z : ∀ i x, iadj (em i) (Z x) = z (iadj (em i) x)
  lift : ∃ C : ℝ, ∀ g : ι → ℂ[X], (∀ i, g i ∈ Adm z c) →
    ∃ q : ℂ[X], X ^ 2 ∣ q ∧ wt q ≤ C ∧ ‖aeval W q - ∑ i, cj (em i) (aeval z (g i))‖ ≤ ζ

attribute [instance] Tree.grp Tree.inn Tree.fin Tree.fι

/-- An operator that acts on orthogonal copies by operators of norm at most `c` has norm at most `c`. -/
theorem norm_sum_cj_le {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {em : ι → D →ₗᵢ[ℂ] F} (horth : ∀ i j x y, i ≠ j → inner ℂ (em i x) (em j y) = 0) {G : ι → D →L[ℂ] D} {c : ℝ}
    (hc : 0 ≤ c) (hG : ∀ i, ‖G i‖ ≤ c) : ‖∑ i, cj (em i) (G i)‖ ≤ c := by
  have hpar : ∀ y : ι → D, ‖∑ i, em i (y i)‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := fun y => by
    have h1 : inner ℂ (∑ i, em i (y i)) (∑ i, em i (y i)) = ∑ i, inner ℂ (y i) (y i) := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.sum_eq_single i]
      · exact (em i).inner_map_map _ _
      · exact fun j _ hj => horth i j _ _ hj.symm
      · exact fun h => absurd (Finset.mem_univ _) h
    have h2 := congrArg (RCLike.re : ℂ → ℝ) h1
    rw [inner_self_eq_norm_sq, map_sum] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun i _ => inner_self_eq_norm_sq _
  have hbes : ∀ x : F, ∑ i, ‖iadj (em i) x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    have h1 := hpar fun i => iadj (em i) x
    set p := ∑ i, em i (iadj (em i) x) with hp
    have h2 : inner ℂ p x = inner ℂ p p := by
      have h3 : inner ℂ p x = ∑ i, inner ℂ (iadj (em i) x) (iadj (em i) x) := by
        rw [hp, sum_inner]
        exact Finset.sum_congr rfl fun i _ => (inner_iadj _ _ _).symm
      have h4 : inner ℂ p p = ∑ i, inner ℂ (iadj (em i) x) (iadj (em i) x) := by
        rw [hp, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · exact (em i).inner_map_map _ _
        · exact fun j _ hj => horth i j _ _ hj.symm
        · exact fun h => absurd (Finset.mem_univ _) h
      rw [h3, h4]
    rw [← h1]
    have h3 : ‖p‖ * ‖p‖ ≤ ‖p‖ * ‖x‖ := by
      have h4 := norm_inner_le_norm (𝕜 := ℂ) p x
      rw [h2, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h4
      linarith
    rcases eq_or_lt_of_le (norm_nonneg p) with h4 | h4
    · rw [← h4, zero_pow two_ne_zero]
      positivity
    · exact pow_le_pow_left₀ h4.le (le_of_mul_le_mul_left h3 h4) 2
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [sum_apply]
  have h1 := hpar fun i => G i (iadj (em i) x)
  change ‖∑ i, em i (G i (iadj (em i) x))‖ ^ 2 ≤ _
  rw [h1, mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hbes x) (sq_nonneg c))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((G i).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hG i) (norm_nonneg _))) 2

/-- **The step of the induction**: two copies of a tree are joined. -/
theorem Tree.double {z : D →L[ℂ] D} {c h ζ : ℝ} {n : ℕ} (hζ : 0 < ζ) (hζ1 : ζ < 1) (hh : 0 ≤ h)
    (T : Tree z c h (ζ / 2) n) : Nonempty (Tree z c h ζ (n + 1)) := by
  obtain ⟨N, W', hW', -, -, -, -, -, -, h1, C, -, h2⟩ := exists_lift_high T.lev hζ hζ1
  obtain ⟨C₀, h3⟩ := T.lift
  let jx : Bool → Fin (N + 1 + 1) := fun σ => if σ then Fin.last (N + 1) else 0
  have hjx : ∀ σ σ', σ ≠ σ' → jx σ ≠ jx σ' := fun σ σ' hσ => by
    cases σ <;> cases σ'
    · exact absurd rfl hσ
    · exact (last_ne_zero N).symm
    · exact last_ne_zero N
    · exact absurd rfl hσ
  have hdist : ‖W' - xop T.Z (N + 1)‖ ≤ ζ := by
    have e1 : W' - xop T.Z (N + 1) = (W' - xop T.W (N + 1)) + xop (T.W - T.Z) (N + 1) := by
      refine ContinuousLinearMap.ext fun x => Cop.ext fun k => ?_
      change W' x k - T.Z (x k) = (W' x k - T.W (x k)) + (T.W (x k) - T.Z (x k))
      abel
    rw [e1]
    have h4 : ‖xop (T.W - T.Z) (N + 1)‖ ≤ ζ / 2 := norm_dg_le (by linarith) fun _ => T.near
    refine (norm_add_le _ _).trans ?_
    linarith
  refine ⟨{ F := Cop T.F (N + 1), W := W', w := fun i => emb 0 (T.w i), m := (N + 2) * T.m, lev := hW',
            Z := xop T.Z (N + 1), norm_Z := norm_dg_le hh fun _ => T.norm_Z, near := hdist,
            ι := Bool × T.ι, lt_card := ?_, em := fun i => (emL (jx i.1)).comp (T.em i.2), orth := ?_, Z_em := ?_,
            em_Z := ?_, lift := ?_ }⟩
  · rw [Fintype.card_prod, Fintype.card_bool]
    have := T.lt_card
    omega
  · rintro ⟨σ, i⟩ ⟨σ', j⟩ x y hij
    change inner ℂ (emb (jx σ) (T.em i x) : Cop T.F (N + 1)) (emb (jx σ') (T.em j y)) = 0
    refine (Cop.inner_emb (E := T.F) _ (jx σ') (T.em j y)).trans ?_
    by_cases hσ : σ = σ'
    · rw [hσ, emb_self]
      exact T.orth i j x y fun h => hij (Prod.ext hσ h)
    · rw [emb_ne (hjx _ _ fun h => hσ h.symm), inner_zero_left]
  · rintro ⟨σ, i⟩ x
    change xop T.Z (N + 1) (emb (jx σ) (T.em i x)) = emb (jx σ) (T.em i (z x))
    rw [← T.Z_em]
    refine Cop.ext fun k => ?_
    rw [xop_apply]
    by_cases hk : k = jx σ
    · rw [hk, emb_self, emb_self]
    · rw [emb_ne hk, emb_ne hk, map_zero]
  · rintro ⟨σ, i⟩ x
    change iadj ((emL (jx σ)).comp (T.em i)) (xop T.Z (N + 1) x) = z (iadj ((emL (jx σ)).comp (T.em i)) x)
    rw [iadj_comp, iadj_comp, iadj_emL, iadj_emL, xop_apply, T.em_Z]
  · refine ⟨C, fun g hg => ?_⟩
    have h4 : ∀ σ, ∃ U ∈ T.lev.WW (Fintype.card (Unit × Bool)),
        ‖U - ∑ i, cj (T.em i) (aeval z (g (σ, i)))‖ ≤ ζ / 2 := fun σ => by
      obtain ⟨q, hq1, -, hq2⟩ := h3 (fun i => g (σ, i)) fun i => hg (σ, i)
      refine ⟨aeval T.W q, T.lev.aeval_mem_WW (by simpa using hq1) ?_, hq2⟩
      have h5 := norm_sum_cj_le T.orth (G := fun i => aeval z (g (σ, i))) (c := 1 / 2) (by norm_num) fun i =>
        (hg (σ, i)).2.2
      have h6 : ‖aeval T.W q‖ ≤ ‖aeval T.W q - ∑ i, cj (T.em i) (aeval z (g (σ, i)))‖ +
          ‖∑ i, cj (T.em i) (aeval z (g (σ, i)))‖ := by
        simpa using norm_add_le (aeval T.W q - ∑ i, cj (T.em i) (aeval z (g (σ, i))))
          (∑ i, cj (T.em i) (aeval z (g (σ, i))))
      linarith
    choose U hU1 hU2 using h4
    obtain ⟨q, hq1, hq2, hq3⟩ := h2 (U false) (hU1 false) (U true) (hU1 true)
    refine ⟨q, ?_, hq2, ?_⟩
    · refine (pow_dvd_pow X ?_).trans hq1
      have : Fintype.card (Unit × Bool) = 2 := by decide
      omega
    · have e1 : ∑ i : Bool × T.ι, cj ((emL (jx i.1)).comp (T.em i.2)) (aeval z (g i)) =
          dl (N + 1) (∑ i, cj (T.em i) (aeval z (g (false, i)))) (∑ i, cj (T.em i) (aeval z (g (true, i)))) := by
        rw [dl_eq, Fintype.sum_prod_type, Fintype.sum_bool, cj_sum, cj_sum]
        refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
        · exact Finset.sum_congr rfl fun i _ => cj_comp (T.em i) (emL (jx false)) _
        · exact Finset.sum_congr rfl fun i _ => cj_comp (T.em i) (emL (jx true)) _
      rw [e1]
      have e2 : ∀ (U U' V V' : T.F →L[ℂ] T.F), dl (N + 1) U U' - dl (N + 1) V V' = dl (N + 1) (U - V) (U' - V') :=
        fun U U' V V' => by
          rw [dl_eq, dl_eq, dl_eq, cj_sub, cj_sub]
          abel
      have h5 : ‖dl (N + 1) (U false) (U true) - dl (N + 1) (∑ i, cj (T.em i) (aeval z (g (false, i))))
          (∑ i, cj (T.em i) (aeval z (g (true, i))))‖ ≤ ζ / 2 := by
        rw [e2]
        exact norm_dl_le (by linarith) (hU2 false) (hU2 true)
      refine (norm_sub_le_norm_sub_add_norm_sub _ (dl (N + 1) (U false) (U true)) _).trans ?_
      linarith

/-- **Many copies.** -/
theorem exists_tree {z : D →L[ℂ] D} {u : Unit → D} {d : ℕ} (hz : IsLevel z u d) {c h : ℝ} (hh : ‖z‖ ≤ h)
    (n : ℕ) : ∀ ζ : ℝ, 0 < ζ → ζ < 1 → Nonempty (Tree z c h ζ n) := by
  induction n with
  | zero =>
    intro ζ hζ _
    have hid : ∀ x : D, iadj (LinearIsometry.id : D →ₗᵢ[ℂ] D) x = x := fun x => iadj_apply LinearIsometry.id x
    refine ⟨{ F := D, W := z, w := u, m := d, lev := hz, Z := z, norm_Z := hh, near := by
                rw [sub_self, norm_zero]
                exact hζ.le,
              ι := Unit, lt_card := by rw [Fintype.card_unit]; exact one_pos, em := fun _ => LinearIsometry.id,
              orth := fun i j _ _ hij => absurd (Subsingleton.elim i j) hij, Z_em := fun _ _ => rfl,
              em_Z := fun _ x => by rw [hid, hid], lift := ⟨c, fun g hg => ⟨g (), (hg ()).1, (hg ()).2.1, ?_⟩⟩ }⟩
    have h1 : ∑ i : Unit, cj (LinearIsometry.id : D →ₗᵢ[ℂ] D) (aeval z (g i)) = aeval z (g ()) := by
      rw [Fintype.univ_unit, Finset.sum_singleton]
      refine ContinuousLinearMap.ext fun x => ?_
      rw [cj_apply, hid]
      rfl
    rw [h1, sub_self, norm_zero]
    exact hζ.le
  | succ n ih =>
    intro ζ hζ hζ1
    obtain ⟨T⟩ := ih (ζ / 2) (half_pos hζ) (by linarith)
    exact T.double hζ hζ1 ((norm_nonneg _).trans hh)

end Tree

end FinInv.CompLat
