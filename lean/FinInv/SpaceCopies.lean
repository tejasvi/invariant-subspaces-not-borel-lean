import FinInv.SpaceFRun
import FinInv.SpaceCoal
import FinInv.SpaceSub

/-!
# The copies of a level in a later level

The notation is that of `FinInv/SpaceSub.lean` and `FinInv/SpaceCoal.lean`. Let `R` be a run with the property `Run.KS`
(`FinInv/SpaceFRun.lean`), and let `m` be fixed.

* `cm_mem_anc`, `cm_mem_AncOf`: the map of a copy takes a symbol to one of its ancestors.
* `jl m d f`: the vector of `E_{m+d}` that has the component `f c ∈ E_m` in the copy `c`. `norm_sq_jl`: this is an
  isometry of the orthogonal sum of the copies.
* `fam_level`: part (c) of a step for families, in terms of the projections `p_z`: `p_z V f` has distance at most
  `2 λ_n ‖f‖` from `V (p_{φ_i(z)} f_i)_i`.
* `sp_jl`: by induction, `p_s (jl f)` has distance at most `4 λ_m ‖jl f‖` from `jl (p_{φ_c(s)} f_c)_c`.
* `io_jl`: a vector `y ∈ E_m`, as a vector of `E_{m+d}`, has the component `|C|^{-1/2} y` in each of the `|C|` copies.
-/

set_option linter.unusedSectionVars false

namespace FinInv.Space

open Filter Topology FinInv.Base0 FinInv.Q81 FinInv.CompLat ISP ISP.Base41 Classical

universe u

section Anc

variable {X : Type u} [TopologicalSpace X] {Z : Set X} {o ω : X} (sc : Scheme X Z o ω) (mp : ∀ n, Maps (sc.b n))
  (m : ℕ)

theorem cm_mem_anc (d : ℕ) : ∀ (c : Cps (sysOf sc mp) m d) (s : KX (sc.V (m + d))),
    cm sc mp m d c s ∈ anc sc.b m d s := by
  induction d with
  | zero => exact fun _ _ => rfl
  | succ d ih => exact fun c s => ⟨(mp (m + d)).φ c.1.2 s, (mp (m + d)).pos c.1.2 s, ih c.2 _⟩

theorem cm_mem_AncOf {d : ℕ} (c : Cps (sysOf sc mp) m d) {s : KX (sc.V (m + d))} {x : X} (hs : 0 < sc.ν (m + d) x s) :
    cm sc mp m d c s ∈ AncOf sc.b sc.ν m x := ⟨d, s, hs, cm_mem_anc sc mp m d c s⟩

end Anc

/-- A bound for each component. -/
theorem norm_toLp_le {ι : Type} [Fintype ι] {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {c : ℝ}
    (hc : 0 ≤ c) {f : ι → E} {g : ι → F} (h : ∀ i, ‖f i‖ ≤ c * ‖g i‖) :
    ‖(WithLp.toLp 2 f : PiLp 2 fun _ : ι => E)‖ ≤ c * ‖(WithLp.toLp 2 g : PiLp 2 fun _ : ι => F)‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

section Copies

variable {X : Type u} [TopologicalSpace X] {Z : Set X} {o ω : X} {sc : Scheme X Z o ω} {mp : ∀ n, Maps (sc.b n)}
  {Sig : Set ℂ} {ζ : ℕ → ℂ} (R : Run (sysOf sc mp) Sig ζ) (m : ℕ)

/-- The vector with given components in the copies. -/
noncomputable def jl : ∀ d, (Cps (sysOf sc mp) m d → (R.st m).lv.E) →ₗ[ℂ] (R.st (m + d)).lv.E
  | 0 => LinearMap.proj ()
  | d + 1 => (R.sp (m + d)).V.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℂ (Bool × (mp (m + d)).A → (R.st (m + d)).lv.E)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun i => jl d ∘ₗ LinearMap.funLeft ℂ (R.st m).lv.E fun c : Cps (sysOf sc mp) m d => (i, c)

theorem jl_zero (f : Cps (sysOf sc mp) m 0 → (R.st m).lv.E) : jl R m 0 f = f () := rfl

theorem jl_succ (d : ℕ) (f : Cps (sysOf sc mp) m (d + 1) → (R.st m).lv.E) :
    jl R m (d + 1) f = (R.sp (m + d)).V (WithLp.toLp 2 fun i => jl R m d fun c => f (i, c)) := rfl

theorem norm_sq_jl (d : ℕ) : ∀ f : Cps (sysOf sc mp) m d → (R.st m).lv.E, ‖jl R m d f‖ ^ 2 = ∑ c, ‖f c‖ ^ 2 := by
  induction d with
  | zero =>
    intro f
    rw [jl_zero]
    exact (Fintype.sum_unique (fun c : Unit => ‖f c‖ ^ 2)).symm
  | succ d ih =>
    intro f
    rw [jl_succ, (R.sp (m + d)).V.norm_map, PiLp.norm_sq_eq_of_L2, sum_cps]
    exact Finset.sum_congr rfl fun i _ => ih fun c => f (i, c)

/-- The components have a common bound. -/
theorem norm_jl_le (d : ℕ) {f : Cps (sysOf sc mp) m d → (R.st m).lv.E} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ c, ‖f c‖ ≤ (√(Fintype.card (Cps (sysOf sc mp) m d)))⁻¹ * K) : ‖jl R m d f‖ ≤ K := by
  have hc := card_cps_pos (sysOf sc mp) m d
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 ?_
  rw [norm_sq_jl]
  refine (Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (hf c) 2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hc.le,
    mul_inv_cancel_left₀ hc.ne']

variable {R}

/-- **One step** for families of vectors. -/
theorem fam_level (hR : R.KS) (n : ℕ) (s : Bool) (z : KX (sc.V (n + 1)))
    (f : PiLp 2 fun _ : Bool × (mp n).A => (R.st n).lv.E) :
    ‖sp R (n + 1) s z ((R.sp n).V f) -
      (R.sp n).V (WithLp.toLp 2 fun i => sp R n (sgn n) ((mp n).φ i.2 z) (f i))‖ ≤ 2 * R.lam n * ‖f‖ := by
  obtain ⟨⟨y, hy, h1⟩, y', hy', h2⟩ := hR.fam n f z
  set x' := (R.sp n).V (WithLp.toLp 2 fun i => sp R n (sgn n) ((mp n).φ i.2 z) (f i)) with hx'
  set x'' := (R.sp n).V (WithLp.toLp 2 fun i => f i - sp R n (sgn n) ((mp n).φ i.2 z) (f i)) with hx''
  have h3 : (R.sp n).V f = x' + x'' := by
    rw [hx', hx'', ← map_add]
    exact congrArg _ (piLp_ext fun i => (add_sub_cancel _ _).symm)
  set Q := sp R (n + 1) s z with hQ
  have h5 : Q y = y := selProj_of_mem _ (lower_le_sel _ s z hy)
  have h6 : Q y' = 0 := selProj_eq_zero _ fun g hg => hy' g (sel_le_upper _ s z hg)
  have h7 : Q ((R.sp n).V f) - x' = Q (x'' - y') - ((x' - y) - Q (x' - y)) := by
    rw [h3, map_add, map_sub, map_sub, h5, h6]
    abel
  rw [h7]
  refine (norm_sub_le _ _).trans ?_
  have h8 : ‖Q (x'' - y')‖ ≤ R.lam n * ‖f‖ := (norm_selProj_le (s := s) (R.st (n + 1)).lv.lev z (x'' - y')).trans h2
  have h9 : ‖(x' - y) - Q (x' - y)‖ ≤ R.lam n * ‖f‖ :=
    (norm_sub_selProj_le (s := s) (R.st (n + 1)).lv.lev z (x' - y)).trans h1
  linarith

theorem sp_jl_aux (hR : R.KS) (d : ℕ) : ∀ (s : KX (sc.V (m + d))) (f : Cps (sysOf sc mp) m d → (R.st m).lv.E),
    ‖sp R (m + d) (sgn (m + d)) s (jl R m d f) - jl R m d fun c => sp R m (sgn m) (cm sc mp m d c s) (f c)‖ ≤
      2 * (∑ i ∈ Finset.range d, R.lam (m + i)) * ‖jl R m d f‖ := by
  induction d with
  | zero =>
    intro s f
    rw [Finset.sum_range_zero, mul_zero, zero_mul]
    exact (norm_le_zero_iff.2 (sub_self _))
  | succ d ih =>
    intro s f
    obtain ⟨g, hg⟩ : ∃ g : PiLp 2 fun _ : Bool × (mp (m + d)).A => (R.st (m + d)).lv.E,
        g = WithLp.toLp 2 fun i => jl R m d fun c => f (i, c) := ⟨_, rfl⟩
    have h0 : jl R m (d + 1) f = (R.sp (m + d)).V g := by rw [hg, jl_succ]
    have h1 := fam_level hR (m + d) (sgn (m + d + 1)) s g
    have h2 : ‖(R.sp (m + d)).V (WithLp.toLp 2 fun i => sp R (m + d) (sgn (m + d)) ((mp (m + d)).φ i.2 s) (g i)) -
        jl R m (d + 1) fun c => sp R m (sgn m) (cm sc mp m (d + 1) c s) (f c)‖ ≤
        2 * (∑ i ∈ Finset.range d, R.lam (m + i)) * ‖g‖ := by
      rw [jl_succ, ← map_sub, (R.sp (m + d)).V.norm_map]
      refine norm_toLp_le (f := fun i => sp R (m + d) (sgn (m + d)) ((mp (m + d)).φ i.2 s) (g i) -
        jl R m d fun c => sp R m (sgn m) (cm sc mp m (d + 1) (i, c) s) (f (i, c))) (g := fun i => g i)
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => (R.lam_pos _).le)) fun i => ?_
      rw [hg]
      exact ih ((mp (m + d)).φ i.2 s) fun c => f (i, c)
    have h3 : ‖(R.sp (m + d)).V g‖ = ‖g‖ := (R.sp (m + d)).V.norm_map g
    rw [h0, h3, Finset.sum_range_succ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    ring

/-- **The projections and the copies.** -/
theorem sp_jl (hR : R.KS) (d : ℕ) (s : KX (sc.V (m + d))) (f : Cps (sysOf sc mp) m d → (R.st m).lv.E) :
    ‖sp R (m + d) (sgn (m + d)) s (jl R m d f) - jl R m d fun c => sp R m (sgn m) (cm sc mp m d c s) (f c)‖ ≤
      4 * R.lam m * ‖jl R m d f‖ := by
  refine (sp_jl_aux m hR d s f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  linarith [sum_lam_le (R := R) m d]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emt R.tw H)

/-- **The diagonal copy.** -/
theorem io_jl (y : (R.st m).lv.E) (d : ℕ) : io e (m + d)
    (jl R m d fun _ => (((√(Fintype.card (Cps (sysOf sc mp) m d)) : ℝ) : ℂ)⁻¹) • y) = io e m y := by
  induction d with
  | zero =>
    have h1 : Fintype.card (Cps (sysOf sc mp) m 0) = 1 := Fintype.card_unit
    rw [jl_zero, h1, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, inv_one, one_smul]
    rfl
  | succ d ih =>
    rw [← ih, ← io_J e (m + d), jl_succ]
    refine congrArg _ (congrArg (R.sp (m + d)).V (piLp_ext fun i => ?_))
    have h1 : ((√(Fintype.card (Cps (sysOf sc mp) m (d + 1))) : ℝ) : ℂ)⁻¹ =
        ((√(Fintype.card (Bool × (mp (m + d)).A)) : ℝ) : ℂ)⁻¹ *
          ((√(Fintype.card (Cps (sysOf sc mp) m d)) : ℝ) : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), card_cps, Fintype.card_prod,
        Fintype.card_bool]
      push_cast
      rfl
    change jl R m d (fun _ => _ • y) = _ • jl R m d fun _ => _ • y
    rw [← map_smul, h1]
    refine congrArg _ (funext fun c => ?_)
    exact mul_smul _ _ _

end Copies

end FinInv.Space
