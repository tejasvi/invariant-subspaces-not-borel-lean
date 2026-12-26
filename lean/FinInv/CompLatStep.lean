import FinInv.CompLatGrid

/-!
# The step from `ℒ(k, N)` to `ℒ(k', N')`

`step : stmt_step` (`FinInv/SpecCompLat.lean`), **Proposition 2.2**, (P1) to (P5). The proof is that of the paper,
with a different choice of `c_r(⊥)` and `c_r(⊤)`; the scales are numbered `0, …, H + 1`.

* `Pts`, `exists_pts`: for every scale `r ≤ H` and every `L ∈ ℒ' = ℒ(k', N')` a point `c_r(L) ∈ X`, by Lemma 2.1, with
  `c_r(L) ⪯_{ε_{r+1}} z` if `L ≤ ⟨z⟩'_s`, and `z ⪯_{2 ε_{r+1}} c_r(L)` if `⟨z⟩'_s ≤ L`;
  `c_{r+1}(L) ⪯_{ε_{r+2}} c_r(L₁)` if `L ≤ L₁` and `r < H`; and `c_r(⊥) = 0` and `c_r(⊤) = 1`. In the paper the points
  `z_q`, `q ∈ Q'`, are chosen such that the last property follows; here `c_r(⊥)` and `c_r(⊤)` are chosen directly, and
  (P5) shows that they have the other properties.
* `card_not_stable`: a scale `r < H` is stable for `L` if `c_r(L) ⪯_δ c_{r+1}(L)`. At most `2 δ^{-2}` scales are not
  stable, because each `χ_i(c_r(L))`, up to small errors, decreases with `r`.
* `phi`: `φ_{(r,t)}(L)` is the infimum of the elements `⟨c_r(L₁)⟩_t`, `L₁ ≥ L`. If `r` is stable for `L` and `t` is
  good for `c_r(L)`, it is `⟨c_r(L)⟩_t` (`phi_eq`). If `L = ⟨z⟩'_s` and `t` is also good for `z`, it is `⟨z⟩_t`
  (`phi_pt`).
* `ncard_P1`, `ncard_P2`: the number of the pairs `(r, t)` for which this does not apply.
-/

namespace FinInv.CompLat

universe u

variable {X : Type u} {χ : ℕ → X → ℝ} {δ : ℝ} {H : ℕ} {ε : ℕ → ℝ} {k N k' N' : ℕ}

/-- The points `c_r(L)`. -/
structure Pts [PartialOrder X] [BoundedOrder X] (χ : ℕ → X → ℝ) (H : ℕ) (ε : ℕ → ℝ) (k' N' : ℕ)
    (c : ℕ → FL χ k' N' → X) : Prop where
  le : ∀ r ≤ H, ∀ L y s, L ≤ pt χ k' N' s y → Below χ (ε (r + 1)) (c r L) y
  ge : ∀ r ≤ H, ∀ L y s, pt χ k' N' s y ≤ L → Below χ (2 * ε (r + 1)) y (c r L)
  down : ∀ r < H, ∀ L L₁, L ≤ L₁ → Below χ (ε (r + 2)) (c (r + 1) L) (c r L₁)
  bot : ∀ r ≤ H, c r ⊥ = ⊥
  top : ∀ r ≤ H, c r ⊤ = ⊤

theorem exists_pts [TopologicalSpace X] [PartialOrder X] [BoundedOrder X] (hχ : IsDetermining χ)
    (hε : Scales χ δ H ε) (hk : 1 ≤ ε 0 * k') (hN : 2 ≤ ε 0 * N') (hnt : Nontrivial (FL χ k' N')) :
    ∃ c, Pts χ H ε k' N' c := by
  -- a point `z q` for every `q ∈ Q'`
  choose τ z hz using fun q : ↥(Grid χ k' N') => q.2
  have h5 : ∀ (q q' : ↥(Grid χ k' N')) s y, gridPt χ k' N' s y = q' → q ≤ q' → Below χ (ε 0) (z q) y :=
    fun q q' s y h1 h2 => below_of_gridPt_le hχ hk hN (s := τ q) (t := s) (by rw [hz, h1]; exact h2)
  have h6 : ∀ (q q' : ↥(Grid χ k' N')) s y, gridPt χ k' N' s y = q' → q' ≤ q → Below χ (ε 0) y (z q) :=
    fun q q' s y h1 h2 => below_of_gridPt_le hχ hk hN (s := s) (t := τ q) (by rw [hz, h1]; exact h2)
  have hmem : ∀ (L : FL χ k' N') s y, L ≤ pt χ k' N' s y → ∀ q ∈ L.left, Below χ (ε 0) (z q) y := fun L s y h q hq =>
    h5 q ⟨_, s, y, rfl⟩ s y rfl (le_pt_iff.1 h q hq)
  have key : ∀ r (L : FL χ k' N'), ∃ x, r ≤ H → (∀ q ∈ L.left, Below χ (ε (r + 1)) (z q) x) ∧
      (∀ y, (∀ q ∈ L.left, Below χ (ε r) (z q) y) → Below χ (ε (r + 1)) x y) ∧ (L = ⊥ → x = ⊥) ∧ (L = ⊤ → x = ⊤) := by
    intro r L
    by_cases hr : r ≤ H
    swap
    · exact ⟨⊥, fun h => absurd h hr⟩
    have e1 : ε 0 ≤ ε (r + 1) := hε.mono (Nat.zero_le _) (by omega)
    have e2 : ε 0 ≤ ε r := hε.mono (Nat.zero_le _) (by omega)
    have e3 := hε.two r hr
    by_cases hL : L = ⊥
    · refine ⟨⊥, fun _ => ⟨fun q hq => ?_, fun y _ => below_of_le hχ (hε.pos _).le bot_le, fun _ => rfl, fun h => ?_⟩⟩
      · exact (hmem L zeroShift ⊥ (hL ▸ bot_le) q hq).mono e1
      · exact absurd (hL.symm.trans h) bot_ne_top
    by_cases hL' : L = ⊤
    · refine ⟨⊤, fun _ => ⟨fun q _ => below_of_le hχ (hε.pos _).le le_top, fun y hy => ?_, fun h => absurd h hL,
        fun _ => rfl⟩⟩
      have h1 := hy ⟨_, zeroShift, ⊤, rfl⟩ (pt_le_iff.1 (hL' ▸ le_top))
      have h2 := h6 ⟨_, zeroShift, ⊤, rfl⟩ ⟨_, zeroShift, ⊤, rfl⟩ zeroShift ⊤ rfl le_rfl
      exact (h2.trans (hε.pos 0).le (hε.pos r).le h1).mono (by linarith)
    · obtain ⟨x, h1, h2⟩ := hε.interp r hr (z '' L.left) {y | ∀ q ∈ L.left, Below χ (ε r) (z q) y} (by
        rintro _ ⟨q, hq, rfl⟩ y hy
        exact hy q hq)
      exact ⟨x, fun _ => ⟨fun q hq => h1 _ ⟨q, hq, rfl⟩, fun y hy => h2 y hy, fun h => absurd h hL,
        fun h => absurd h hL'⟩⟩
  choose c hc using key
  refine ⟨c, ⟨fun r hr L y s h => ?_, fun r hr L y s h => ?_, fun r hr L L₁ h => ?_, fun r hr => (hc r ⊥ hr).2.2.1 rfl,
    fun r hr => (hc r ⊤ hr).2.2.2 rfl⟩⟩
  · exact (hc r L hr).2.1 y fun q hq => (hmem L s y h q hq).mono (hε.mono (Nat.zero_le _) (by omega))
  · have h1 := (hc r L hr).1 _ (pt_le_iff.1 h)
    have h2 := h6 ⟨_, s, y, rfl⟩ ⟨_, s, y, rfl⟩ s y rfl le_rfl
    have e1 : ε 0 ≤ ε (r + 1) := hε.mono (Nat.zero_le _) (by omega)
    exact (h2.trans (hε.pos 0).le (hε.pos _).le h1).mono (by linarith)
  · exact (hc (r + 1) L hr).2.1 _ fun q hq => (hc r L₁ hr.le).1 q (DedekindCut.left_subset_left_iff.2 h hq)

section Count

variable [TopologicalSpace X] [PartialOrder X] [BoundedOrder X] {c : ℕ → FL χ k' N' → X}

open Classical in
/-- At most `2 δ^{-2}` scales are not stable. -/
theorem card_not_stable (hχ : IsDetermining χ) (hε : Scales χ δ H ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc : Pts χ H ε k' N' c) (L : FL χ k' N') :
    ((Finset.univ.filter fun r : Fin H => ¬ Below χ δ (c r L) (c (r + 1) L)).card : ℝ) ≤ 2 / δ ^ 2 := by
  let D : ℕ → Finset (Fin H) := fun i => Finset.univ.filter fun r : Fin H => δ < χ i (c r L) - χ i (c (r + 1) L)
  -- one function
  have h1 : ∀ i : ℕ, ((i : ℝ) + 1) * δ ≤ 1 → ((D i).card : ℝ) ≤ 2 / δ := fun i hi => by
    have h2 : ∀ r < H, 0 ≤ χ i (c r L) - χ i (c (r + 1) L) + ε (r + 2) := fun r hr => by
      have h3 := hc.down r hr L L le_rfl i ((mul_le_mul_of_nonneg_left
        ((hε.le_half (by omega)).trans (by linarith)) (by positivity)).trans hi)
      linarith
    have h3 : ((D i).card : ℝ) * δ ≤ ∑ r : Fin H, (χ i (c r L) - χ i (c (r + 1) L) + ε (r + 2)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun r hr => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ => h2 r r.2)
      have h4 := (Finset.mem_filter.1 hr).2
      have h5 := hε.pos (r + 2)
      linarith
    have h4 : ∑ r : Fin H, (χ i (c r L) - χ i (c (r + 1) L) + ε (r + 2)) =
        χ i (c 0 L) - χ i (c H L) + ∑ r ∈ Finset.range H, ε (r + 2) := by
      rw [Fin.sum_univ_eq_sum_range fun r => χ i (c r L) - χ i (c (r + 1) L) + ε (r + 2), Finset.sum_add_distrib,
        Finset.sum_range_sub' fun r => χ i (c r L)]
    have h5 := hε.sum_le (le_refl H)
    have h6 := hε.top
    have h7 := hχ.le_one i (c 0 L)
    have h8 := hχ.nonneg i (c H L)
    rw [le_div_iff₀ hδ]
    linarith
  -- all functions
  have h2 : (Finset.univ.filter fun r : Fin H => ¬ Below χ δ (c r L) (c (r + 1) L)) ⊆
      (Finset.range ⌊1 / δ⌋₊).biUnion D := fun r hr => by
    have h3 := (Finset.mem_filter.1 hr).2
    unfold Below at h3
    push Not at h3
    obtain ⟨i, hi, h4⟩ := h3
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 ?_, Finset.mem_filter.2 ⟨Finset.mem_univ r, by linarith⟩⟩
    refine Nat.lt_of_succ_le (Nat.le_floor ?_)
    rw [le_div_iff₀ hδ]
    push_cast
    exact hi
  have h3 : ∀ i ∈ Finset.range ⌊1 / δ⌋₊, ((D i).card : ℝ) ≤ 2 / δ := fun i hi => by
    refine h1 i ?_
    have h4 : ((i + 1 : ℕ) : ℝ) ≤ ⌊1 / δ⌋₊ := by exact_mod_cast Finset.mem_range.1 hi
    have h5 := h4.trans (Nat.floor_le (by positivity))
    rw [le_div_iff₀ hδ] at h5
    push_cast at h5
    exact h5
  have h4 : ((Finset.univ.filter fun r : Fin H => ¬ Below χ δ (c r L) (c (r + 1) L)).card : ℝ) ≤
      ∑ i ∈ Finset.range ⌊1 / δ⌋₊, ((D i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card h2).trans Finset.card_biUnion_le
  refine h4.trans ((Finset.sum_le_sum h3).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / δ)) (by positivity)).trans
    (le_of_eq ?_)
  rw [div_mul_div_comm, one_mul, sq]

end Count

section Prod

theorem ncard_eq_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {x | P x}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  congr 1
  ext x
  simp

theorem ncard_prod_le {m n : ℕ} (P : Fin m × Fin n → Prop) {b : ℝ} (h : ∀ r, ({j | P (r, j)}.ncard : ℝ) ≤ b) :
    ({p | P p}.ncard : ℝ) ≤ m * b := by
  classical
  have h1 : {p | P p}.ncard = ∑ r : Fin m, {j | P (r, j)}.ncard := by
    simp only [ncard_eq_card, Finset.card_filter]
    exact Fintype.sum_prod_type _
  rw [h1]
  push_cast
  refine (Finset.sum_le_sum fun r _ => h r).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem ncard_prod_le' {m n : ℕ} (P : Fin m × Fin n → Prop) {b : ℝ} (h : ∀ j, ({r | P (r, j)}.ncard : ℝ) ≤ b) :
    ({p | P p}.ncard : ℝ) ≤ n * b := by
  classical
  have h1 : {p | P p}.ncard = ∑ j : Fin n, {r | P (r, j)}.ncard := by
    simp only [ncard_eq_card, Finset.card_filter]
    exact Fintype.sum_prod_type_right _
  rw [h1]
  push_cast
  refine (Finset.sum_le_sum fun r _ => h r).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Prod

section Inf

variable {P Q : Type} [PartialOrder P] [CompleteLattice Q]

/-- The increasing map `L ↦ inf {f L₁ : L ≤ L₁}`. -/
def infAbove (f : P → Q) : P →o Q where
  toFun L := ⨅ M : {M : P // L ≤ M}, f M.1
  monotone' L _ h := le_iInf fun M => iInf_le (fun M : {M : P // L ≤ M} => f M.1) ⟨M.1, h.trans M.2⟩

theorem infAbove_apply (f : P → Q) (L : P) : infAbove f L = ⨅ M : {M : P // L ≤ M}, f M.1 := rfl

theorem infAbove_le (f : P → Q) (L : P) : infAbove f L ≤ f L :=
  iInf_le (fun M : {M : P // L ≤ M} => f M.1) ⟨L, le_rfl⟩

theorem le_infAbove {f : P → Q} {L : P} {a : Q} (h : ∀ L₁, L ≤ L₁ → a ≤ f L₁) : a ≤ infAbove f L :=
  le_iInf fun M => h M.1 M.2

end Inf

/-- The map `φ_{(r,t)}`. -/
noncomputable def phi (k N : ℕ) (c : ℕ → FL χ k' N' → X) (r : ℕ) (t : Shift) : FL χ k' N' →o FL χ k N :=
  infAbove fun L => pt χ k N t (c r L)

section Phi

variable [PartialOrder X] [BoundedOrder X] {c : ℕ → FL χ k' N' → X}

theorem phi_eq (hε : Scales χ δ H ε) (hδ : 0 < δ) (hk : (k : ℝ) * (2 * δ) ≤ 1) (hc : Pts χ H ε k' N' c) {r : ℕ}
    (hr : r < H) {t : Shift} {L : FL χ k' N'} (h1 : Below χ δ (c r L) (c (r + 1) L))
    (h2 : Good χ k N (N * (2 * δ)) t (c r L)) : phi k N c r t L = pt χ k N t (c r L) := by
  refine le_antisymm (infAbove_le _ L) (le_infAbove fun L₁ hL₁ => ?_)
  refine pt_le_of_good hδ.le hk h2 ((h1.trans hδ.le (hε.pos _).le (hc.down r hr L L₁ hL₁)).mono ?_)
  have := hε.le_half (r := r + 2) (by omega)
  linarith

theorem phi_bot [TopologicalSpace X] (hχ : IsDetermining χ) (hc : Pts χ H ε k' N' c) {r : ℕ} (hr : r ≤ H) (t : Shift) :
    phi k N c r t ⊥ = ⊥ := by
  refine le_bot_iff.1 ((infAbove_le _ ⊥).trans ?_)
  rw [hc.bot r hr, pt_bot hχ]

theorem phi_top [TopologicalSpace X] (hχ : IsDetermining χ) (hc : Pts χ H ε k' N' c) {r : ℕ} (hr : r ≤ H) (t : Shift) :
    phi k N c r t ⊤ = ⊤ := by
  refine top_le_iff.1 (le_infAbove fun L₁ hL₁ => ?_)
  rw [top_le_iff.1 hL₁, hc.top r hr, pt_top hχ]

/-- For stable scales and good shifts `φ(⟨z⟩'_s) = ⟨z⟩_t`. -/
theorem phi_pt (hε : Scales χ δ H ε) (hδ : 0 < δ) (hk : (k : ℝ) * (2 * δ) ≤ 1) (hc : Pts χ H ε k' N' c) {r : ℕ}
    (hr : r < H) {t s : Shift} {z : X}
    (h1 : Below χ δ (c r (pt χ k' N' s z)) (c (r + 1) (pt χ k' N' s z)))
    (h2 : Good χ k N (N * (2 * δ)) t (c r (pt χ k' N' s z))) (h3 : Good χ k N (N * (2 * δ)) t z) :
    phi k N c r t (pt χ k' N' s z) = pt χ k N t z := by
  have h4 := hε.le_half (r := r + 1) (by omega)
  have h5 := hε.pos (r + 1)
  refine (phi_eq hε hδ hk hc hr h1 h2).trans (le_antisymm ?_ ?_)
  · exact pt_le_of_good hδ.le hk h2 ((hc.le r hr.le _ z s le_rfl).mono (by linarith))
  · exact pt_le_of_good hδ.le hk h3 ((hc.ge r hr.le _ z s le_rfl).mono (by linarith))

end Phi

section Exceptions

variable [TopologicalSpace X] [PartialOrder X] [BoundedOrder X] {c : ℕ → FL χ k' N' → X} {u : ℕ}

theorem ncard_not_stable (hχ : IsDetermining χ) (hε : Scales χ δ H ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc : Pts χ H ε k' N' c) (L : FL χ k' N') :
    ({p : Fin H × Fin u | ¬ Below χ δ (c p.1 L) (c (p.1 + 1) L)}.ncard : ℝ) ≤ u * (2 / δ ^ 2) := by
  classical
  refine ncard_prod_le' (fun p : Fin H × Fin u => ¬ Below χ δ (c p.1 L) (c (p.1 + 1) L)) fun _ => ?_
  rw [ncard_eq_card]
  exact card_not_stable hχ hε hδ hδ1 hc L

theorem ncard_not_good (hχ : IsDetermining χ) {β : ℝ} (hβ : 0 ≤ β) (x : ℕ → X) :
    ({p : Fin H × Fin u | ¬ Good χ k N β (shiftOf p.2) (x p.1)}.ncard : ℝ) ≤ H * (k * (β * u + 1)) := by
  classical
  refine ncard_prod_le (fun p : Fin H × Fin u => ¬ Good χ k N β (shiftOf p.2) (x p.1)) fun r => ?_
  rw [ncard_eq_card]
  exact card_not_good hχ hβ (x r)

/-- (P2), with the number of the exceptions. -/
theorem ncard_P2 (hχ : IsDetermining χ) (hε : Scales χ δ H ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : (k : ℝ) * (2 * δ) ≤ 1) (hc : Pts χ H ε k' N' c) (L : FL χ k' N') :
    ({p : Fin H × Fin u | phi k N c p.1 (shiftOf p.2) L ≠ pt χ k N (shiftOf p.2) (c p.1 L)}.ncard : ℝ) ≤
      u * (2 / δ ^ 2) + H * (k * (N * (2 * δ) * u + 1)) := by
  have h1 := ncard_not_stable (u := u) hχ hε hδ hδ1 hc L
  have h2 := ncard_not_good (k := k) (N := N) (H := H) (u := u) hχ (β := N * (2 * δ)) (by positivity) fun r => c r L
  refine le_trans ?_ (add_le_add h1 h2)
  have h3 : {p : Fin H × Fin u | phi k N c p.1 (shiftOf p.2) L ≠ pt χ k N (shiftOf p.2) (c p.1 L)} ⊆
      {p | ¬ Below χ δ (c p.1 L) (c (p.1 + 1) L)} ∪ {p | ¬ Good χ k N (N * (2 * δ)) (shiftOf p.2) (c p.1 L)} := by
    intro p hp
    by_contra h4
    rw [Set.mem_union, not_or] at h4
    exact hp (phi_eq hε hδ hk hc p.1.2 (not_not.1 h4.1) (not_not.1 h4.2))
  exact_mod_cast (Set.ncard_le_ncard h3 (Set.toFinite _)).trans (Set.ncard_union_le _ _)

/-- (P1), with the number of the exceptions. -/
theorem ncard_P1 (hχ : IsDetermining χ) (hε : Scales χ δ H ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : (k : ℝ) * (2 * δ) ≤ 1) (hc : Pts χ H ε k' N' c) (z : X) (s : Shift) :
    ({p : Fin H × Fin u | phi k N c p.1 (shiftOf p.2) (pt χ k' N' s z) ≠ pt χ k N (shiftOf p.2) z}.ncard : ℝ) ≤
      u * (2 / δ ^ 2) + (H * (k * (N * (2 * δ) * u + 1)) + H * (k * (N * (2 * δ) * u + 1))) := by
  generalize hL : pt χ k' N' s z = L
  have h1 := ncard_not_stable (u := u) hχ hε hδ hδ1 hc L
  have h2 := ncard_not_good (k := k) (N := N) (H := H) (u := u) hχ (β := N * (2 * δ)) (by positivity) fun r => c r L
  have h2' := ncard_not_good (k := k) (N := N) (H := H) (u := u) hχ (β := N * (2 * δ)) (by positivity) fun _ => z
  refine le_trans ?_ (add_le_add h1 (add_le_add h2 h2'))
  have h3 : {p : Fin H × Fin u | phi k N c p.1 (shiftOf p.2) L ≠ pt χ k N (shiftOf p.2) z} ⊆
      {p | ¬ Below χ δ (c p.1 L) (c (p.1 + 1) L)} ∪ ({p | ¬ Good χ k N (N * (2 * δ)) (shiftOf p.2) (c p.1 L)} ∪
        {p | ¬ Good χ k N (N * (2 * δ)) (shiftOf p.2) z}) := by
    intro p hp
    by_contra h4
    rw [Set.mem_union, Set.mem_union, not_or, not_or] at h4
    subst hL
    exact hp (phi_pt hε hδ hk hc p.1.2 (not_not.1 h4.1) (not_not.1 h4.2.1) (not_not.1 h4.2.2))
  exact_mod_cast (Set.ncard_le_ncard h3 (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add_left (Set.ncard_union_le _ _) _))

end Exceptions

/-- The parameters `δ`, `u` and `H`. -/
theorem exists_params (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N) {η : ℝ} (hη : 0 < η) :
    ∃ (δ : ℝ) (u H : ℕ), 0 < δ ∧ δ ≤ η ∧ (k : ℝ) * (2 * δ) ≤ 1 ∧ 0 < u ∧ 0 < H ∧
      u * (2 / δ ^ 2) + (H * (k * (N * (2 * δ) * u + 1)) + H * (k * (N * (2 * δ) * u + 1))) ≤ η * (H * u) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨δ, hδ, hδη, hδk, hδN⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ (k : ℝ) * (2 * δ) ≤ 1 ∧ 4 * k * N * δ ≤ η / 3 := by
    refine ⟨min η (min (1 / (2 * k)) (η / (12 * k * N))), lt_min hη (lt_min (by positivity) (by positivity)),
      min_le_left _ _, ?_, ?_⟩
    · have h1 := (min_le_right η _).trans (min_le_left (1 / (2 * (k : ℝ))) (η / (12 * k * N)))
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    · have h1 := (min_le_right η _).trans (min_le_right (1 / (2 * (k : ℝ))) (η / (12 * k * N)))
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
  obtain ⟨u, hu⟩ := exists_nat_ge (2 * k / (η / 3))
  obtain ⟨H, hH⟩ := exists_nat_ge (2 / δ ^ 2 / (η / 3))
  have hu' : (0 : ℝ) < u := lt_of_lt_of_le (by positivity) hu
  have hH' : (0 : ℝ) < H := lt_of_lt_of_le (by positivity) hH
  rw [div_le_iff₀ (by positivity)] at hu hH
  refine ⟨δ, u, H, hδ, hδη, hδk, by exact_mod_cast hu', by exact_mod_cast hH', ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hH hu'.le
  have h2 := mul_le_mul_of_nonneg_left hδN (mul_nonneg hH'.le hu'.le)
  have h3 := mul_le_mul_of_nonneg_left hu hH'.le
  calc u * (2 / δ ^ 2) + (H * (k * (N * (2 * δ) * u + 1)) + H * (k * (N * (2 * δ) * u + 1)))
      = u * (2 / δ ^ 2) + (H * u * (4 * k * N * δ) + H * (2 * k)) := by ring
    _ ≤ u * (H * (η / 3)) + (H * u * (η / 3) + H * (u * (η / 3))) := add_le_add h1 (add_le_add h2 h3)
    _ = η * (H * u) := by ring

/-- The numbers `k'` and `N'`. -/
theorem exists_kN {e η : ℝ} (he : 0 < e) (heη : e ≤ η) :
    ∃ k' N' : ℕ, 1 / η ≤ k' ∧ 1 / η ≤ N' ∧ 1 ≤ k' ∧ 1 ≤ N' ∧ 1 ≤ e * k' ∧ 2 ≤ e * N' := by
  have hη := he.trans_le heη
  obtain ⟨k', hk'⟩ := exists_nat_ge (1 / e)
  obtain ⟨N', hN'⟩ := exists_nat_ge (2 / e)
  have hinv : 1 / η ≤ 1 / e := one_div_le_one_div_of_le he heη
  have h1 : 1 / η ≤ k' := hinv.trans hk'
  have h2 : 1 / η ≤ N' := (hinv.trans (div_le_div_of_nonneg_right one_le_two he.le)).trans hN'
  have h3 : (0 : ℝ) < k' := lt_of_lt_of_le (by positivity) h1
  have h4 : (0 : ℝ) < N' := lt_of_lt_of_le (by positivity) h2
  rw [div_le_iff₀ he] at hk' hN'
  exact ⟨k', N', h1, h2, by exact_mod_cast h3, by exact_mod_cast h4, by linarith, by linarith⟩

/-- **Proposition 2.2**, (P1) to (P5). -/
theorem step : stmt_step.{u} := by
  intro X _ _ _ hX χ hχ k N hk1 hN1 η hη hη1
  have _ := hX.compact
  have _ := hX.orderClosed
  obtain ⟨δ, u, H, hδ, hδη, hδk, hu0, hH0, hb⟩ := exists_params k N hk1 hN1 hη
  obtain ⟨ε, hε⟩ := exists_scales hχ hδ H
  have hε0η : ε 0 ≤ η := (hε.le_half (Nat.zero_le _)).trans (by linarith)
  obtain ⟨k', N', h1, h2, h3, h4, h5, h6⟩ := exists_kN (hε.pos 0) hε0η
  obtain ⟨c, hc⟩ := exists_pts hχ hε h5 h6 (nontrivial_FL hχ h3 h4)
  have hsmall : ∀ r : Fin H, 2 * ε ((r : ℕ) + 1) ≤ η := fun r => by
    have := hε.le_half (r := (r : ℕ) + 1) (by omega)
    linarith
  have hcard : ((Fintype.card (Fin H × Fin u) : ℕ) : ℝ) = H * u := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  have hδ1 : δ ≤ 1 := hδη.trans hη1.le
  have h0 : (0 : ℝ) ≤ H * (k * (N * (2 * δ) * u + 1)) := by positivity
  refine ⟨k', N', h1, h2, Fin H × Fin u, inferInstance, ⟨(⟨0, hH0⟩, ⟨0, hu0⟩)⟩, fun p => shiftOf p.2,
    fun p => phi k N c p.1 (shiftOf p.2), fun L p => c p.1 L,
    fun p => ⟨phi_bot hχ hc p.1.2.le _, phi_top hχ hc p.1.2.le _⟩, fun z s => ?_, fun L => ?_,
    fun L z s => ⟨fun h p => ?_, fun h p => ?_⟩, fun L p => infAbove_apply _ L, fun a b s s' h => ?_⟩
  · rw [hcard]
    exact (ncard_P1 hχ hε hδ hδ1 hδk hc z s).trans hb
  · rw [hcard]
    refine (ncard_P2 hχ hε hδ hδ1 hδk hc L).trans (le_trans ?_ hb)
    linarith
  · refine (hc.le _ p.1.2.le L z s h).mono ?_
    linarith [hsmall p.1, hε.pos ((p.1 : ℕ) + 1)]
  · exact (hc.ge _ p.1.2.le L z s h).mono (hsmall p.1)
  · exact (below_of_pt_le hχ h5 h6 h).mono hε0η

end FinInv.CompLat
