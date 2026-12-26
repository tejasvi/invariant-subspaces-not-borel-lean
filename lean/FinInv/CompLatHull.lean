import FinInv.CompLatHRun
import FinInv.CompLatFull
import FinInv.CompLatRefl

/-!
# Subsets that determine the algebra, and reflexive operators

`theorem84 : stmt_theorem84` (`FinInv/SpecCompLatHull.lean`): **Theorem 8.4** of T. S. Tomar, "Compact lattices of
invariant subspaces", version 3, together with Theorem 1.1. `theorem13a : stmt_theorem13a`
(`FinInv/SpecCompLatRefl.lean`): **Theorem 1.3(a)**, the case in which all families consist of the set `X`.

Let `T` be the operator for a run with the property `Run.Hull` (`FinInv/CompLatHRun.lean`), `S = S_{n₀}(l)`, and let
`B` be an operator with `‖B‖ ≤ 1` that leaves `H_z` invariant for all `z ∈ S`.

* `inner_block_le`: let `x ∈ E_{n+1}` be in the lower space of `z⁻` and `y ∈ E_{n+1}` orthogonal to the upper space of
  `z⁺`. Then `|⟨y, B x⟩| ≤ 16 λ_{n+1} ‖x‖ ‖y‖`, because `P_z x` is close to `x`, `P_z y` is close to `0` and
  `B P_z = P_z B P_z`.
* `exists_W`: hence by part (g) of the step the compression of `B` to `E_n`, `n ≥ n₀`, has distance at most `λ_n` from
  an operator that commutes with `S_n`.
* `comm_of_algOf`: in the limit `B T = T B`.
* `algOf_eq`: so `Alg {H_z : z ∈ S} = 𝒲(T)`, by `mem_polyWOT` and `polyWOT_subset`.
* `polyWOT_affine_eq`: `𝒲(α⁻¹ T + a) = 𝒲(T)`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Filter Topology FinInv.Base0 FinInv.Q81 FinInv.ContLat ISP ISP.Base41 Classical Polynomial

universe u v

section Hull

variable {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] {χ : ℕ → X → ℝ} [hχ : Fact (IsDetermining χ)]
  {Sig : Set ℂ} {ζ : ℕ → ℂ} {R : Run χ Sig ζ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (e : Emt R.tw H) {B : H →L[ℂ] H} (hB : ‖B‖ ≤ 1)
include hB

/-- **The hypothesis of part (g).** -/
theorem inner_block_le (n : ℕ) {z : X} (hBz : ∀ u ∈ Hz e z, B u ∈ Hz e z) {x y : (R.st n).lv.E}
    (hx : x ∈ bl (R.st n).lv.lev (Sel false (R.pt n zeroShift z)))
    (hy : ∀ g ∈ bl (R.st n).lv.lev (Sel true (zpl hχ.out (R.st n).k (R.st n).N z)), inner ℂ y g = 0) :
    ‖inner ℂ (io e n y) (B (io e n x))‖ ≤ 16 * R.lam n * ‖x‖ * ‖y‖ := by
  have hB' : ∀ u, ‖B u‖ ≤ ‖u‖ := fun u => by
    have := B.le_of_opNorm_le hB u
    rwa [one_mul] at this
  have h1 : ‖Pz e z (io e n x) - io e n x‖ ≤ 8 * R.lam n * ‖x‖ := Pz_inner e n z fun t => selProj_of_mem _
    (lower_le_sel _ _ _ (sel_mono _ _ (pt_mono hχ.out (show zeroShift ≤ t from t.2.1) le_rfl) hx))
  have h2 : ‖Pz e z (io e n y)‖ ≤ 8 * R.lam n * ‖y‖ := Pz_outer e n z fun t => selProj_eq_zero _ fun g hg =>
    hy g (sel_le_upper _ _ _ (sel_mono _ _ (pt_le_zpl hχ.out _ _ z t) hg))
  have h3 : Pz e z (B (Pz e z (io e n x))) = B (Pz e z (io e n x)) := (mem_Hz e).1 (hBz _ (Pz_mem e z _))
  have h4 : inner ℂ (io e n y) (B (io e n x)) = inner ℂ (Pz e z (io e n y)) (B (Pz e z (io e n x))) -
      inner ℂ (io e n y) (B (Pz e z (io e n x) - io e n x)) := by
    rw [inner_Pz, h3, map_sub, inner_sub_right, sub_sub_cancel]
  have h5 := (norm_inner_le_norm (𝕜 := ℂ) (Pz e z (io e n y)) (B (Pz e z (io e n x)))).trans
    (mul_le_mul h2 ((hB' _).trans (norm_Pz_le e z _)) (norm_nonneg _) (by have := R.lam_pos n; positivity))
  have h6 := (norm_inner_le_norm (𝕜 := ℂ) (io e n y) (B (Pz e z (io e n x) - io e n x))).trans
    (mul_le_mul_of_nonneg_left ((hB' _).trans h1) (norm_nonneg _))
  rw [(io e n).norm_map] at h5 h6
  rw [h4]
  refine (norm_sub_le _ _).trans ((add_le_add h5 h6).trans (le_of_eq ?_))
  ring

variable {Λ : ℕ → Type v} {S : ∀ n, Λ n → Set X} (hR : R.Hull S)
include hR

/-- **The compression of `B`.** -/
theorem exists_W (n : ℕ) (l : Λ n) (hBS : ∀ z ∈ S n l, ∀ u ∈ Hz e z, B u ∈ Hz e z) :
    ∃ W : (R.st n).lv.E →L[ℂ] (R.st n).lv.E, W * (R.st n).lv.S = (R.st n).lv.S * W ∧
      ∀ x, ‖cpr e B n x - W x‖ ≤ R.lam n * ‖x‖ := by
  obtain ⟨W, h1, h2⟩ := hR.pg n _ ⟨l, rfl⟩ (cpr e B (n + 1)) (norm_cpr_le e hB (n + 1)) fun p hp x hx y hy => by
    obtain ⟨z, hz, rfl⟩ := hp
    rw [cpr_apply, inner_pj]
    exact inner_block_le e hB (n + 1) (hBS z hz) hx hy
  refine ⟨W, h1, fun x => ?_⟩
  -- the vector `D x - W x` is tested with itself
  obtain ⟨y, hy⟩ : ∃ y, y = cpr e B n x - W x := ⟨_, rfl⟩
  have h3 := h2 x y
  rw [cpr_apply, inner_pj] at h3
  have h4 : ∀ x : (R.st n).lv.E, io e (n + 1) ((R.sp n).V (cp fun _ => x)) = io e n x := fun x => io_J e n x
  rw [h4, h4, ← inner_pj, ← cpr_apply, ← inner_sub_right, ← hy, inner_self_eq_norm_sq_to_K, norm_pow] at h3
  have h5 : ‖((‖y‖ : ℝ) : ℂ)‖ = ‖y‖ := Complex.norm_of_nonneg (norm_nonneg y)
  have h6 : ‖y‖ ^ 2 ≤ (R.st n).lam * ‖x‖ * ‖y‖ := by
    rw [← h5]
    rw [h5]
    refine le_trans (le_of_eq ?_) h3
    exact (congrArg (· ^ 2) h5).symm
  rw [← hy]
  rcases (norm_nonneg y).eq_or_lt with h7 | h7
  · rw [← h7]
    have := R.lam_pos n
    positivity
  · rw [sq] at h6
    exact le_of_mul_le_mul_right h6 h7

/-- **In the limit** `B` commutes with `T`. -/
theorem comm_of_algOf {n₀ : ℕ} (hBS : ∀ n ≥ n₀, ∃ l, ∀ z ∈ S n l, ∀ u ∈ Hz e z, B u ∈ Hz e z) (u : H) :
    B (e.T u) = e.T (B u) := by
  refine e.closed_induction (p := fun u => B (e.T u) = e.T (B u)) (isClosed_eq (B.continuous.comp e.T.continuous)
    (e.T.continuous.comp B.continuous)) 0 (fun m _ (y : (R.st m).lv.E) => ?_) u
  obtain ⟨u, hu⟩ : ∃ u, u = io e m y := ⟨_, rfl⟩
  change B (e.T (io e m y)) = e.T (B (io e m y))
  rw [← hu]
  -- the two sequences
  have hbil : ∀ {A : ℕ → H →L[ℂ] H} {A₀ : H →L[ℂ] H} {w : ℕ → H} {w₀ : H}, Tendsto A atTop (𝓝 A₀) →
      Tendsto w atTop (𝓝 w₀) → Tendsto (fun n => A n (w n)) atTop (𝓝 (A₀ w₀)) := fun {A A₀ w w₀} h1 h2 =>
    ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := H) (F := H)).continuous.tendsto (A₀, w₀)).comp (h1.prodMk_nhds h2)
  have hproj : ∀ {w : ℕ → H} {w₀ : H}, Tendsto w atTop (𝓝 w₀) → Tendsto (fun n => io e n (pj e n (w n))) atTop (𝓝 w₀) :=
    fun {w w₀} h1 => by
      have h2 : Tendsto (fun n => io e n (pj e n (w n - w₀))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 h1)
        rw [(io e n).norm_map]
        exact norm_pj_le e n _
      have h3 := h2.add (tendsto_io_pj e w₀)
      rw [zero_add] at h3
      exact h3.congr fun n => by rw [← map_add, ← map_add, sub_add_cancel]
  have t1 : Tendsto (fun n => io e n (pj e n (B (e.st n u)))) atTop (𝓝 (B (e.T u))) :=
    hproj ((B.continuous.tendsto _).comp (hbil e.tendsto_T tendsto_const_nhds))
  have t2 : Tendsto (fun n => e.st n (io e n (pj e n (B u)))) atTop (𝓝 (e.T (B u))) :=
    hbil e.tendsto_T (tendsto_io_pj e (B u))
  refine tendsto_nhds_unique t1 ?_
  have t3 : Tendsto (fun n => io e n (pj e n (B (e.st n u))) - e.st n (io e n (pj e n (B u)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 2 * R.lam n * ‖y‖) atTop (𝓝 0) := by
      have h2 := (R.tendsto_lam.const_mul 2).mul_const ‖y‖
      rwa [mul_zero, zero_mul] at h2
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop (max m n₀)] with n hn
    obtain ⟨x, hx⟩ := exists_lift e ((le_max_left _ _).trans hn) y
    have hxn : ‖x‖ = ‖y‖ := by rw [← (io e n).norm_map, hx, (io e m).norm_map]
    obtain ⟨l, hl⟩ := hBS n ((le_max_right _ _).trans hn)
    obtain ⟨W, h2, h3⟩ := exists_W e hB hR n l hl
    have h4 : e.st n u = io e n ((R.st n).lv.S x) := by
      rw [hu, ← hx]
      exact e.st_self n x
    have h5 : e.st n (io e n (pj e n (B u))) = io e n ((R.st n).lv.S (cpr e B n x)) := by
      rw [cpr_apply, hx, ← hu]
      exact e.st_self n _
    have hS : ∀ w, ‖(R.st n).lv.S w‖ ≤ ‖w‖ := fun w => by
      have := (R.st n).lv.S.le_of_opNorm_le (R.st n).lv.lev.norm.le w
      rwa [one_mul] at this
    rw [h4, h5, ← cpr_apply, ← map_sub, (io e n).norm_map]
    have h6 : cpr e B n ((R.st n).lv.S x) - (R.st n).lv.S (cpr e B n x) =
        (cpr e B n ((R.st n).lv.S x) - W ((R.st n).lv.S x)) - (R.st n).lv.S (cpr e B n x - W x) := by
      have h7 : W ((R.st n).lv.S x) = (R.st n).lv.S (W x) := DFunLike.congr_fun h2 x
      rw [map_sub, h7]
      abel
    have h7 := (h3 ((R.st n).lv.S x)).trans (mul_le_mul_of_nonneg_left (hS x) (R.lam_pos n).le)
    have h8 := (hS (cpr e B n x - W x)).trans (h3 x)
    rw [h6]
    rw [hxn] at h7 h8
    refine (norm_sub_le _ _).trans ?_
    linarith
  have h1 := t3.add t2
  rw [zero_add] at h1
  exact h1.congr fun n => sub_add_cancel _ _

omit hB in
/-- **The algebra** of the operators that leave the spaces `H_z`, `z ∈ S`, invariant. -/
theorem algOf_eq [CompactSpace X] [OrderClosedTopology X] (hinc : ∀ n l, ∃ l', S (n + 1) l' = S n l) (n₀ : ℕ)
    (l₀ : Λ n₀) : algOf (isoLat e) (S n₀ l₀) = polyWOT e.T := by
  refine Set.Subset.antisymm (fun B hB => ?_) fun B hB z _ => polyWOT_subset H e.T hB _ (Hz_mem_Lat e z)
  have hB' : ∀ z ∈ S n₀ l₀, ∀ u ∈ Hz e z, B u ∈ Hz e z := hB
  have hsets : ∀ n ≥ n₀, ∃ l, S n l = S n₀ l₀ := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨l₀, rfl⟩
    | succ n _ ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨l', hl'⟩ := hinc n l
      exact ⟨l', hl'.trans hl⟩
  -- a multiple of norm at most one
  have ha : 0 < ‖B‖ + 1 := by positivity
  obtain ⟨a, haa⟩ : ∃ a : ℂ, a = ((‖B‖ + 1 : ℝ) : ℂ) := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := haa ▸ Complex.ofReal_ne_zero.2 ha.ne'
  have han : ‖a‖ = ‖B‖ + 1 := by rw [haa, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have h1 : ‖a⁻¹ • B‖ ≤ 1 := by
    rw [norm_smul, norm_inv, han, inv_mul_le_iff₀ ha]
    linarith
  have h2 := comm_of_algOf e h1 hR (n₀ := n₀) fun n hn => by
    obtain ⟨l, hl⟩ := hsets n hn
    exact ⟨l, fun z hz u hu => (Hz e z).smul_mem _ (hB' z (hl ▸ hz) u hu)⟩
  refine mem_polyWOT e hR.good (ContinuousLinearMap.ext fun u => ?_)
  have h3 : a⁻¹ • B (e.T u) = e.T (a⁻¹ • B u) := h2 u
  rw [map_smul] at h3
  exact smul_right_injective _ (inv_ne_zero ha0) h3

end Hull

/-- `𝒲(α⁻¹ T + a) = 𝒲(T)`. -/
theorem polyWOT_affine_eq {T : ell2 →L[ℂ] ell2} {α : ℂ} (hα : α ≠ 0) (a : ℂ) :
    polyWOT (α⁻¹ • T + a • 1) = polyWOT T := by
  refine Set.Subset.antisymm ?_ (polyWOT_affine hα a)
  have h1 := polyWOT_affine (T := α⁻¹ • T + a • 1) (inv_ne_zero hα) (-(α * a))
  have h2 : (α⁻¹)⁻¹ • (α⁻¹ • T + a • (1 : ell2 →L[ℂ] ell2)) + (-(α * a)) • 1 = T := by
    refine ContinuousLinearMap.ext fun x => ?_
    change (α⁻¹)⁻¹ • (α⁻¹ • T x + a • x) + (-(α * a)) • x = T x
    rw [inv_inv, smul_add, smul_inv_smul₀ hα, smul_smul, add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  rwa [h2] at h1

/-! ### The theorem -/

/-- The assertion of the theorem for `X`, the families `S n` and `Σ`. -/
def RealizedH (X : Type u) [TopologicalSpace X] [PartialOrder X] {Λ : ℕ → Type v} (S : ∀ n, Λ n → Set X)
    (Sig : Set ℂ) : Prop :=
  ∃ T : ell2 →L[ℂ] ell2, spectrum ℂ T = Sig ∧
    (∃ e : X ≃o ↥(Lat T), @IsHomeomorph X ↥(Lat T) _ (strongLat T) e ∧
      (∀ a b, a < b → ¬ FiniteDimensional ℂ ↥((e b : Submodule ℂ ell2) ⊓ (e a : Submodule ℂ ell2)ᗮ)) ∧
        ∀ n l, algOf e (S n l) = polyWOT T) ∧
    (∀ B : ell2 →L[ℂ] ell2, B * T = T * B → B ∈ polyWOT T) ∧
    (∀ E : ell2 →L[ℂ] ell2, E * E = E → E * T = T * E → E = 0 ∨ E = 1) ∧
    ∀ M : Submodule ℂ ell2, M ∈ Lat T → Mᗮ ∈ Lat T → M = ⊥ ∨ M = ⊤

/-- The theorem for sets `Σ` in normal position. -/
theorem normalized_hull {X : Type u} [TopologicalSpace X] [Lattice X] [BoundedOrder X] [Nontrivial X]
    (hX : IsCompactOrderedLattice X) {Λ : ℕ → Type v} [∀ n, TopologicalSpace (Λ n)] [∀ n, CompactSpace (Λ n)]
    [∀ n, Nonempty (Λ n)] {S : ∀ n, Λ n → Set X} (hS : ∀ n, LowerHemi (S n)) (hns : ∀ n l, ¬ SplittingSet (S n l))
    (hinc : ∀ n l, ∃ l', S (n + 1) l' = S n l) {Sig : Set ℂ} (hSk : IsCompact Sig) (hSc : IsConnected Sig)
    (h0 : (0 : ℂ) ∈ Sig)
    (h8 : ∀ z ∈ Sig, ‖z‖ ≤ 1 / 8) (hJ : SmallPoly Sig 0) : RealizedH X S Sig := by
  obtain ⟨χ₀, hχ₀⟩ := functions X hX
  obtain ⟨χ, hχ, hflat⟩ := exists_flat hχ₀
  have _ : Fact (IsDetermining χ) := ⟨hχ⟩
  have _ := hX.compact
  have _ := hX.orderClosed
  obtain ⟨ζ, R, e, hR, hT⟩ := exists_limit3 (χ := χ) hflat hS hns hX hJ hSc hSk.isClosed h0 h8
  exact ⟨e.T, hT, ⟨isoLat e, isHomeomorph_isoLat e, fun a b hab => not_finiteDimensional_Hz e hab,
    fun n l => algOf_eq e hR hinc n l⟩,
    fun B hB => mem_polyWOT e hR.good hB, fun A hA hAT => eq_zero_or_one_of_idem e hA hAT,
    fun M hM hM' => eq_bot_or_top_of_reducing e hM hM'⟩

theorem RealizedH.affine {X : Type u} [TopologicalSpace X] [PartialOrder X] {Λ : ℕ → Type v}
    {S : ∀ n, Λ n → Set X} {Sig : Set ℂ} {α : ℂ} (hα : α ≠ 0) (a : ℂ)
    (h : RealizedH X S ((fun z => α * (z - a)) '' Sig)) : RealizedH X S Sig := by
  obtain ⟨T, hT, h1, h4, h2, h3⟩ := h
  have hLat : Lat (α⁻¹ • T + a • 1) = Lat T := Lat_smul_add T (inv_ne_zero hα) a
  refine ⟨α⁻¹ • T + a • 1, ?_, ?_, fun B hB => polyWOT_affine hα a (h4 B (comm_of_affine hα a hB)),
    fun A hA hAT => h2 A hA (comm_of_affine hα a hAT),
    fun M hM hM' => h3 M (hLat ▸ hM) (hLat ▸ hM')⟩
  · ext z
    rw [mem_spectrum_affine T hα a z, hT]
    refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
    rintro ⟨w, hw, hwz⟩
    have h5 : w - a = z - a := mul_left_cancel₀ hα hwz
    rwa [← sub_left_inj.1 h5]
  · rw [← polyWOT_affine_eq hα a, strongLat_eq] at h1
    rw [strongLat_eq, hLat]
    exact h1

/-- **Theorem 8.4**, with Theorem 1.1 and a statement on idempotents. -/
theorem theorem84 : stmt_theorem84.{u, v} := by
  intro X _ _ _ hX Λ _ _ _ S hSl hns hinc Sig hSc hS
  obtain ⟨s₀, hs₀⟩ := hS.nonempty
  obtain ⟨a, ha, hmax⟩ := hSc.exists_isMaxOn hS.nonempty
    (f := fun z : ℂ => ‖z - (s₀ + 1)‖) (continuous_id.sub continuous_const).norm.continuousOn
  have hmax' : ∀ z ∈ Sig, ‖z - (s₀ + 1)‖ ≤ ‖a - (s₀ + 1)‖ := fun z hz => hmax hz
  have hne : a ≠ s₀ + 1 := fun h => by
    have h1 := hmax' s₀ hs₀
    have h2 : s₀ - (s₀ + 1) = -1 := by ring
    rw [h2, norm_neg, norm_one, h, sub_self, norm_zero] at h1
    linarith
  have hJ : SmallPoly Sig a := small_of_peak Sig a hSc (peak_of_disc Sig a (s₀ + 1) hne hmax')
  obtain ⟨r, hr⟩ := hSc.isBounded.subset_closedBall a
  have hr' : ∀ z ∈ Sig, ‖z - a‖ ≤ r := fun z hz => by
    rw [← dist_eq_norm]
    exact hr hz
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr' a ha)
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 1 / (8 * (r + 1)) := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hα]
    positivity
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα0.ne'
  have hφ : Continuous fun z : ℂ => (α : ℂ) * (z - a) := continuous_const.mul (continuous_id.sub continuous_const)
  let _ := hX.lattice
  let _ := hX.boundedOrder
  refine RealizedH.affine hαc a (normalized_hull hX hSl hns hinc (hSc.image hφ) (hS.image _ hφ.continuousOn)
    ⟨a, ha, by simp⟩ ?_ (smallPoly_image hαc hJ))
  rintro _ ⟨z, hz, rfl⟩
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0.le]
  calc α * ‖z - a‖ ≤ α * (r + 1) := mul_le_mul_of_nonneg_left ((hr' z hz).trans (by linarith)) hα0.le
    _ = 1 / 8 := by rw [hα]; field_simp

/-- **Theorem 1.3(a).** -/
theorem theorem13a : stmt_theorem13a.{u} := by
  intro X _ _ _ hX hns Sig h1 h2
  obtain ⟨T, hT, ⟨e, he, hgap, halg⟩, h3, h4, h5⟩ := theorem84.{u, 0} X hX (fun _ => Unit) (fun _ _ => Set.univ)
    (fun _ U _ => by
      by_cases hU : U.Nonempty
      · exact (congrArg IsOpen (Set.eq_univ_of_forall fun _ => by
          change (Set.univ ∩ U).Nonempty
          rwa [Set.univ_inter])).mpr isOpen_univ
      · exact (congrArg IsOpen (Set.eq_empty_of_forall_notMem fun _ h => hU (by
          change (Set.univ ∩ U).Nonempty at h
          rwa [Set.univ_inter] at h))).mpr isOpen_empty)
    (fun _ _ ⟨p, q, hp, hq, hpq⟩ => hns ⟨p, q, hp, hq, fun x => hpq x trivial⟩) (fun _ _ => ⟨(), rfl⟩) Sig h1 h2
  refine ⟨T, ?_, hT, ⟨e, he, hgap⟩, h3, h4, h5⟩
  rw [← halg 0 ()]
  refine Set.Subset.antisymm (fun B hB a _ => hB _ (e a).2) fun B hB M hM => ?_
  obtain ⟨a, ha⟩ := e.surjective ⟨M, hM⟩
  have h6 := hB a trivial
  rwa [ha] at h6

end FinInv.CompLat
