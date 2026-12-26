import FinInv.TreeLTop
import FinInv.GenLComm
import FinInv.CompLatRefl

/-!
# Three branches determine the algebra `𝒲(T)`

The notation is that of `FinInv/TreeLTop.lean` and `FinInv/SpecTreeL.lean`. This belongs to T. S. Tomar, "Operators
with invariant subspaces do not form a Borel set", Proposition 7.2: let `s` be a sequence such that `x_i = (i)⌢s`,
`i = 0, 1, 2`, are branches of `S`. Every operator `B` that leaves the subspaces of `x_0`, `x_1`, `x_2` invariant
belongs to `𝒲(T)`. The method is due to Yuan and Ren, see the paper.

* `comm_of_near`: let `n_k → ∞`, and suppose that the compression of `B` to `E_{n_k}` is close to an operator that
  commutes with `S_{n_k}`, with the bound `λ_{n_k}`. Then `B` commutes with `T`.
* `form_le`: let the subspace of a branch `x` be invariant under `B`, `‖B‖ ≤ 1`, and let the node `nod x j` be born at
  the time `m`. If `u ∈ E_m` belongs to the lower space of the label `(nod x j, false)`, and if `y ∈ E_m` is
  orthogonal to its upper space, then `|⟨B u, y⟩| ≤ 8 λ_m ‖u‖ ‖y‖`. Indeed, `u` is almost fixed by the projection of
  `x`, and `y` is almost annihilated by it.
* `near_level`: the nodes `nod x_i j`, `i = 0, 1, 2`, are born at the same time `n + 1`. So part (g) of the step from
  `E_n` to `E_{n+1}` for the three labels gives an operator that commutes with `S_n` and is close to the compression
  of `B` to `E_n`.
* `commutes`: hence `B` commutes with `T`. `partC`: part (c) of the theorem, by part (b).
-/

set_option linter.unusedSectionVars false

namespace FinInv.TreeL

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Gen FinInv.FinHt Classical Polynomial Filter Topology

section General

variable {R : GT {0}} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : Emt R.tw H)

/-- **Compressions that almost commute.** -/
theorem comm_of_near {B : H →L[ℂ] H} {f : ℕ → ℕ} (hf : Tendsto f atTop atTop)
    (h : ∀ k, ∃ W : (R.lv (f k)).E →L[ℂ] (R.lv (f k)).E, W * (R.lv (f k)).S = (R.lv (f k)).S * W ∧
      ∀ x, ‖pj e (f k) (B (io e (f k) x)) - W x‖ ≤ R.lam (f k) * ‖x‖) (z : H) : B (e.T z) = e.T (B z) := by
  have hst : ∀ {x : ℕ → H} {y : H}, Tendsto x atTop (𝓝 y) → Tendsto (fun n => e.st n (x n)) atTop (𝓝 (e.T y)) :=
    fun {x y} hx => ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := H) (F := H)).continuous.tendsto (e.T, y)).comp
      (e.tendsto_T.prodMk_nhds hx)
  have hP : ∀ {x : ℕ → H} {y : H}, Tendsto x atTop (𝓝 y) → Tendsto (fun n => io e n (pj e n (x n))) atTop (𝓝 y) :=
    fun {x y} hx => by
      have h1 : Tendsto (fun n => io e n (pj e n (x n - y))) atTop (𝓝 0) :=
        squeeze_zero_norm (fun n => by
          rw [(io e n).norm_map]
          exact norm_pj_le e n _) (tendsto_iff_norm_sub_tendsto_zero.1 hx)
      have h2 := h1.add (tendsto_io_pj e y)
      rw [zero_add] at h2
      refine h2.congr fun n => ?_
      rw [map_sub, map_sub, sub_add_cancel]
  have hz := tendsto_io_pj e z
  have ha := (hP ((B.continuous.tendsto _).comp (hst hz))).comp hf
  have hb := (hst (hP ((B.continuous.tendsto _).comp hz))).comp hf
  have hlam : Tendsto (fun k => 2 * R.lam (f k) * ‖z‖) atTop (𝓝 0) := by
    have h1 := ((R.tendsto_lam.comp hf).const_mul 2).mul_const ‖z‖
    rwa [mul_zero, zero_mul] at h1
  refine sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (le_of_tendsto_of_tendsto' (ha.sub hb).norm hlam fun k => ?_)
    (norm_nonneg _)))
  obtain ⟨W, hW, h1⟩ := h k
  obtain ⟨x, hx⟩ : ∃ x, x = pj e (f k) z := ⟨_, rfl⟩
  have hxz : ‖x‖ ≤ ‖z‖ := hx ▸ norm_pj_le e (f k) z
  have hSx : ∀ y, ‖(R.lv (f k)).S y‖ ≤ ‖y‖ := fun y => by
    have h2 := (R.lv (f k)).S.le_of_opNorm_le (R.lv (f k)).lev.norm.le y
    rwa [one_mul] at h2
  have hl := R.lam_pos (f k)
  have hst' : ∀ y, e.st (f k) (io e (f k) y) = io e (f k) ((R.lv (f k)).S y) := fun y => e.st_self (f k) y
  change ‖io e (f k) (pj e (f k) (B (e.st (f k) (io e (f k) (pj e (f k) z))))) -
    e.st (f k) (io e (f k) (pj e (f k) (B (io e (f k) (pj e (f k) z)))))‖ ≤ _
  rw [← hx, hst', hst', ← map_sub, (io e (f k)).norm_map]
  have h2 : pj e (f k) (B (io e (f k) ((R.lv (f k)).S x))) - (R.lv (f k)).S (pj e (f k) (B (io e (f k) x))) =
      (pj e (f k) (B (io e (f k) ((R.lv (f k)).S x))) - W ((R.lv (f k)).S x)) -
        (R.lv (f k)).S (pj e (f k) (B (io e (f k) x)) - W x) := by
    have h3 : W ((R.lv (f k)).S x) = (R.lv (f k)).S (W x) := DFunLike.congr_fun hW x
    rw [map_sub, h3]
    abel
  rw [h2]
  have h3 := (h1 ((R.lv (f k)).S x)).trans (mul_le_mul_of_nonneg_left (hSx x) hl.le)
  have h4 := (hSx _).trans (h1 x)
  have h5 := mul_le_mul_of_nonneg_left hxz hl.le
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- Strong limits of polynomials belong to `𝒲(T)`. -/
theorem mem_polyWOT_of_seq {T B : H →L[ℂ] H} {p : ℕ → ℂ[X]}
    (hp : ∀ x, Tendsto (fun n => aeval T (p n) x) atTop (𝓝 (B x))) : B ∈ polyWOT T := by
  intro s ε hε
  have h1 : ∀ v ∈ s, ∀ᶠ n in atTop, ‖inner ℂ v.2 ((B - aeval T (p n)) v.1)‖ < ε := fun v _ => by
    have h2 : Tendsto (fun n => (inner ℂ v.2 (B v.1 - aeval T (p n) v.1) : ℂ)) atTop
        (𝓝 (inner ℂ v.2 (B v.1 - B v.1))) :=
      tendsto_const_nhds.inner (tendsto_const_nhds.sub (hp v.1))
    rw [sub_self, inner_zero_right] at h2
    have h4 := h2.norm
    rw [norm_zero] at h4
    exact h4.eventually_lt_const hε
  obtain ⟨n, hn⟩ := ((eventually_all_finset s).2 h1).exists
  exact ⟨p n, hn⟩

end General

variable {L : Type} [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L] {S : ℕ → Bool} {B : ell2 →L[ℂ] ell2}

/-- **The quadratic form** for the label of a branch at a birth. -/
theorem form_le (hB : ∀ v, ‖B v‖ ≤ ‖v‖) {x : ↥(Brs S)}
    (hx : ∀ v ∈ Hz (Un.br x : Un L ↥(Brs S)), B v ∈ Hz (Un.br x : Un L ↥(Brs S))) {m j : ℕ} (hj : bt (nod x j) = m)
    {u y : ((gl L S).lv m).E} (hu : u ∈ bl ((gl L S).lv m).lev (Sel false (lab L S m (nod x j) hj.le false)))
    (hy : ∀ g ∈ bl ((gl L S).lv m).lev (Sel true (lab L S m (nod x j) hj.le false)), inner ℂ y g = (0 : ℂ)) :
    ‖(inner ℂ (io (el L S) m y) (B (io (el L S) m u)) : ℂ)‖ ≤ 8 * (gl L S).lam m * ‖u‖ * ‖y‖ := by
  subst hj
  have hq := brI_birth L S x j
  have h1 := rate_Ps_io (el L S) (brs L x) hq u
  have h2 := rate_Ps_io (el L S) (brs L x) hq y
  have h3 : sp (gl L S) (bt (nod x j)) (sgn (bt (nod x j))) (lab L S _ (nod x j) le_rfl false) u = u :=
    selProj_of_mem _ (lower_le_sel _ _ _ hu)
  have h4 : sp (gl L S) (bt (nod x j)) (sgn (bt (nod x j))) (lab L S _ (nod x j) le_rfl false) y = 0 :=
    selProj_eq_zero _ fun g hg => hy g (sel_le_upper _ _ _ hg)
  rw [h3] at h1
  rw [h4, map_zero, sub_zero] at h2
  obtain ⟨U, hU⟩ : ∃ U, U = io (el L S) (bt (nod x j)) u := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = io (el L S) (bt (nod x j)) y := ⟨_, rfl⟩
  have hUn : ‖U‖ = ‖u‖ := by rw [hU, (io (el L S) _).norm_map]
  have hYn : ‖Y‖ = ‖y‖ := by rw [hY, (io (el L S) _).norm_map]
  rw [← hU] at h1 ⊢
  rw [← hY] at h2 ⊢
  have h5 : Ps (el L S) (brs L x) (B (Ps (el L S) (brs L x) U)) = B (Ps (el L S) (brs L x) U) :=
    hx _ (Ps_mem (el L S) (brs L x) U)
  have h6 : (inner ℂ Y (B U) : ℂ) = inner ℂ (Ps (el L S) (brs L x) Y) (B (Ps (el L S) (brs L x) U)) -
      inner ℂ Y (B (Ps (el L S) (brs L x) U - U)) := by
    rw [inner_Ps, h5, map_sub, inner_sub_right, sub_sub_cancel]
  have h7 := (norm_inner_le_norm (𝕜 := ℂ) (Ps (el L S) (brs L x) Y) (B (Ps (el L S) (brs L x) U))).trans
    (mul_le_mul h2 (((hB _).trans (norm_Ps_le (el L S) (brs L x) U)).trans hUn.le) (norm_nonneg _)
      (by have := (gl L S).lam_pos (bt (nod x j)); positivity))
  have h8 := (norm_inner_le_norm (𝕜 := ℂ) Y (B (Ps (el L S) (brs L x) U - U))).trans
    (mul_le_mul hYn.le ((hB _).trans h1) (norm_nonneg _) (norm_nonneg _))
  rw [h6]
  refine (norm_sub_le _ _).trans ((add_le_add h7 h8).trans (le_of_eq ?_))
  ring

/-- **One level.** -/
theorem near_level (hB : ∀ v, ‖B v‖ ≤ ‖v‖) {x : Fin 3 → ↥(Brs S)}
    (hx : ∀ i, ∀ v ∈ Hz (Un.br (x i) : Un L ↥(Brs S)), B v ∈ Hz (Un.br (x i) : Un L ↥(Brs S))) {n j : ℕ}
    (hj : ∀ i, bt (nod (x i) j) = n + 1) (hinj : Function.Injective fun i => nod (x i) j) :
    ∃ W : ((gl L S).lv n).E →L[ℂ] ((gl L S).lv n).E, W * ((gl L S).lv n).S = ((gl L S).lv n).S * W ∧
      ∀ u, ‖pj (el L S) n (B (io (el L S) n u)) - W u‖ ≤ (gl L S).lam n * ‖u‖ := by
  obtain ⟨ϖ, hϖ, hg, hlam⟩ : ∃ ϖ : ℝ, 0 < ϖ ∧ PG ((gl L S).lv n) ((gl L S).lam n) ((gl L S).lv (n + 1)) ((gl L S).V n)
      (tri L (Vt (n + 1))) ϖ ∧ 128 * (gl L S).lam (n + 1) ≤ ϖ ^ 2 := (spT L S n).pg
  have hl := (gl L S).lam_pos (n + 1)
  have hl1 : (gl L S).lam (n + 1) ≤ 1 := ((gl L S).pow (n + 1)).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have h8 : 8 * (gl L S).lam (n + 1) ≤ ϖ := by
    refine (pow_le_pow_iff_left₀ (by positivity) hϖ.le two_ne_zero).1 (le_trans ?_ hlam)
    have h1 := mul_le_mul_of_nonneg_left hl1 hl.le
    rw [mul_pow, sq ((gl L S).lam (n + 1))]
    linarith
  let v : Fin 3 → Vt (n + 1) := fun i => (⟨nod (x i) j, (hj i).le⟩, false)
  have hv : Function.Injective v := fun i i' h => hinj (congrArg (fun w : Vt (n + 1) => (w.1 : ℕ)) h)
  obtain ⟨C, hC⟩ : ∃ C, C = Comm.cpr (el L S) B (n + 1) := ⟨_, rfl⟩
  have hCa : ∀ a b, (inner ℂ b (C a) : ℂ) = inner ℂ (io (el L S) (n + 1) b) (B (io (el L S) (n + 1) a)) := fun a b => by
    rw [hC, Comm.cpr_apply, inner_pj]
  have hC1 : ‖C‖ ≤ 1 := hC ▸ Comm.norm_cpr_le (el L S)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact hB v) (n + 1)
  obtain ⟨W, hW, h1⟩ := hg _ (Or.inr ⟨v, hv, rfl⟩) C hC1 (by
    rintro _ ⟨i, rfl⟩ a ha b hb
    rw [hCa]
    refine (form_le hB (hx i) (hj i) ha hb).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 (norm_nonneg a)) (norm_nonneg b))
  refine ⟨W, hW, fun u => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, d = pj (el L S) n (B (io (el L S) n u)) - W u := ⟨_, rfl⟩
  have h2 := h1 u d
  have h3 : (inner ℂ ((gl L S).V n (cp fun _ => d)) (C ((gl L S).V n (cp fun _ => u))) : ℂ) =
      inner ℂ d (pj (el L S) n (B (io (el L S) n u))) := by
    have h4 : ∀ a, io (el L S) (n + 1) ((gl L S).V n (cp fun _ => a)) = io (el L S) n a := fun a => io_J (el L S) n a
    rw [hCa, h4, h4, inner_pj]
  rw [h3, ← inner_sub_right, ← hd, inner_self_eq_norm_sq_to_K, norm_pow] at h2
  have h4 : ‖((‖d‖ : ℝ) : ℂ)‖ = ‖d‖ := Complex.norm_of_nonneg (norm_nonneg d)
  have h5 : ‖d‖ * ‖d‖ ≤ (gl L S).lam n * ‖u‖ * ‖d‖ := by
    refine le_trans (le_of_eq ?_) h2
    rw [← sq]
    exact (congrArg (· ^ 2) h4).symm
  rw [← hd]
  rcases (norm_nonneg d).eq_or_lt with h6 | h6
  · rw [← h6]
    exact mul_nonneg ((gl L S).lam_pos n).le (norm_nonneg u)
  · exact le_of_mul_le_mul_right h5 h6

/-- **Operators that leave the three subspaces invariant** commute with `T`. -/
theorem commutes {s : ℕ → ℕ} (h : ∀ i : Fin 3, cons i s ∈ Brs S)
    (hx : ∀ i : Fin 3, ∀ v ∈ Hz (Un.br ⟨_, h i⟩ : Un L ↥(Brs S)), B v ∈ Hz (Un.br ⟨_, h i⟩ : Un L ↥(Brs S))) :
    B * fL L S = fL L S * B := by
  -- a multiple of `B` with norm at most `1`
  have ha : 0 < ‖B‖ + 1 := by positivity
  obtain ⟨a, haa⟩ : ∃ a : ℂ, a = ((‖B‖ + 1 : ℝ) : ℂ) := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := haa ▸ Complex.ofReal_ne_zero.2 ha.ne'
  have han : ‖a‖ = ‖B‖ + 1 := by rw [haa, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hB : ∀ v, ‖(a⁻¹ • B) v‖ ≤ ‖v‖ := fun v => by
    rw [_root_.smul_apply, norm_smul, norm_inv, han, inv_mul_le_iff₀ ha]
    refine (B.le_opNorm v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    linarith
  -- the birth times
  let x : Fin 3 → ↥(Brs S) := fun i => ⟨cons i s, h i⟩
  let f : ℕ → ℕ := fun k => nod (cons 0 s) (k + 1) - 1
  have hpos : ∀ k, f k + 1 = nod (cons 0 s) (k + 1) := fun k => rfl
  have hbt : ∀ k (i : Fin 3), bt (nod (x i) (k + 1)) = f k + 1 := fun k i => by
    rw [hpos]
    exact bt_twin (Nat.le_of_lt_succ i.2) s k
  have hf : Tendsto f atTop atTop := tendsto_atTop_mono (fun k => by
    have h1 := le_bt_nod (x 0) (k + 1)
    rw [hbt k 0] at h1
    exact Nat.le_of_succ_le_succ h1) tendsto_id
  have hinj : ∀ k, Function.Injective fun i => nod (x i) (k + 1) := fun k i i' h1 =>
    Fin.ext ((nod_inj h1).2 0 (Nat.succ_pos k))
  have h1 := comm_of_near (el L S) (B := a⁻¹ • B) hf fun k => near_level (L := L) hB (x := x)
    (fun i v hv => Submodule.smul_mem _ _ (hx i v hv)) (hbt k) (hinj k)
  refine ContinuousLinearMap.ext fun z => ?_
  have h2 : a⁻¹ • B (fL L S z) = fL L S (a⁻¹ • B z) := h1 z
  rw [map_smul] at h2
  exact smul_right_injective _ (inv_ne_zero ha0) h2

/-- **Part (c).** -/
theorem partC (S : ℕ → Bool) (hb : PartB (fL L S)) : PartC (fL L S) (isoZ (L := L) (S := S)) := by
  intro s h
  have h1 : ∀ B : ell2 →L[ℂ] ell2, (∀ i : Fin 3, ∀ y ∈ Hz (Un.br ⟨_, h i⟩ : Un L ↥(Brs S)),
      B y ∈ Hz (Un.br ⟨_, h i⟩ : Un L ↥(Brs S))) → B ∈ polyWOT (fL L S) := fun B hB => by
    obtain ⟨⟨q, hq⟩, -⟩ := hb B (commutes h hB)
    exact mem_polyWOT_of_seq hq
  have h2 := polyWOT_subset ell2 (fL L S)
  exact ⟨Set.Subset.antisymm (fun B hB => h1 B hB) fun B hB i => h2 hB _ (Hz_mem_Lat _),
    Set.Subset.antisymm (fun B hB => h1 B fun i => hB _ (Hz_mem_Lat _)) h2⟩

end FinInv.TreeL
