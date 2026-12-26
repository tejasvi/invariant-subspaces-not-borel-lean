import FinInv.TreeLClus
import FinInv.CompLatMain
import FinInv.GenLHgt
import FinInv.TreeBranch

/-!
# The lattice of the invariant subspaces and its topology

The notation is that of `FinInv/TreeLOrd.lean`. This belongs to T. S. Tomar, "Operators with invariant subspaces do
not form a Borel set", Proposition 6.4.

* `exists_eq_Hz`, `isoZ`: the map `z ↦ Hz z` is an isomorphism of `L ⊔ [S]` onto `Lat T`. The proof follows
  `FinInv/CompLatMain.lean`. Every chain in `L ⊔ [S]` has at most `|L| + 1` elements, so least and greatest elements
  exist (`FinInv/GenLHgt.lean`).
* `continuous_Pz`: for every vector `v` the vector `Pz x v` depends continuously on the branch `x`. If two branches
  have the node `nod x k` in common, then the distance of the two vectors is at most twice the bound `er` at the birth
  time of this node.
* `lim_branch`: let `U` be an ultrafilter on `[S]` such that `Pz x v → Pz z v` along `U` for all `v`, with
  `z ∈ L ⊔ [S]`. Then `z` is a branch `x₀`, and `U` converges to `x₀`. By `node_lim` the nodes of `x` at the time `m`
  are constant along `U`. If they belong to a branch `x₀`, then `U` converges to `x₀`. Otherwise they are equal to one
  node `t` for all large `m`. Then `Hz z = 0` by `both_zero`. But for a unit vector `u` in a block that belongs to a
  label of `t` the number `⟨Pz x u, u⟩` is at least `1/4`, a contradiction.
* `closedEmbedding`: so the map of the branches into `Lat T` is a homeomorphism onto a closed subset, for the strong
  operator topology. `partA`: part (a) of the theorem.
-/

set_option linter.unusedSectionVars false

namespace FinInv.TreeL

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Gen FinInv.FinHt Classical Polynomial Filter Topology

variable {L : Type} [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L] {S : ℕ → Bool}

/-- **All invariant subspaces.** -/
theorem exists_eq_Hz {N : Submodule ℂ ell2} (hN : N ∈ Lat (fL L S)) : ∃ b : Un L ↥(Brs S), Hz b = N := by
  have hL := Un.heightLE (L := L) (V := ↥(Brs S))
  have h1 : ∀ v ∈ N, ∃ a : Un L ↥(Brs S), v ∈ Hz a ∧ Hz a ≤ N := fun v hv => by
    obtain ⟨a, ha, hmin⟩ := GenL.exists_least hL (A := {c | v ∈ Hz c}) ⟨⊤, Pz_top v⟩ fun a ha b hb => Hz_inf ha hb
    refine ⟨a, ha, fun x hx => mem_of_inner hN.1 fun w hw => ?_⟩
    obtain ⟨c, hc, hcw⟩ := exists_prj (L := L) (S := S) (v := v) (w := w) fun q => by
      rw [← inner_conj_symm, hw _ (aeval_mem_of_Lat hN hv q), map_zero]
    exact (Submodule.mem_orthogonal _ _).1 (mem_Hz_orth.2 hcw) x (Hz_mono (hmin c hc) hx)
  obtain ⟨b, hb, hmax⟩ := GenL.exists_greatest hL (A := {c | Hz c ≤ N}) ⟨⊥, fun x hx => by
      rw [← mem_Hz.1 hx, Pz_bot]
      exact N.zero_mem⟩ fun a ha b hb x hx => mem_of_inner hN.1 fun w hw => by
        have h2 : ∀ c : Un L ↥(Brs S), Hz c ≤ N → Pz c w = 0 := fun c hc =>
          mem_Hz_orth.1 ((Submodule.mem_orthogonal _ _).2 fun u hu => hw u (hc hu))
        exact (Submodule.mem_orthogonal _ _).1 (mem_Hz_orth.2 (Pz_sup (h2 a ha) (h2 b hb))) x hx
  refine ⟨b, le_antisymm hb fun v hv => ?_⟩
  obtain ⟨a, ha, haN⟩ := h1 v hv
  exact Hz_mono (hmax a haN) ha

/-- **The isomorphism** `z ↦ Hz z`. -/
noncomputable def isoZ : Un L ↥(Brs S) ≃o ↥(Lat (fL L S)) :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun z => (⟨Hz z, Hz_mem_Lat z⟩ : ↥(Lat (fL L S))))
    fun _ _ => Hz_le_iff) fun N => by
      obtain ⟨b, hb⟩ := exists_eq_Hz N.2
      exact ⟨b, Subtype.ext hb⟩

theorem coe_isoZ (z : Un L ↥(Brs S)) : (isoZ z : Submodule ℂ ell2) = Hz z := rfl

theorem latProj_isoZ (z : Un L ↥(Brs S)) (x : ell2) : latProj (isoZ z) x = Pz z x := by
  have _ : CompleteSpace (Hz z) := (isClosed_Hs (el L S) (thr z)).completeSpace_coe
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := Hz z) (Ps_mem (el L S) (thr z) x) fun w hw => ?_
  have h1 : (inner ℂ (Pz z x) w : ℂ) = inner ℂ x (Pz z w) := inner_Ps (el L S) (thr z) x w
  rw [inner_sub_left, h1, mem_Hz.1 hw, sub_self]

/-! ### Continuity -/

theorem nod_congr {x y : ℕ → ℕ} : ∀ {k : ℕ}, (∀ i < k, x i = y i) → nod x k = nod y k
  | 0, _ => rfl
  | k + 1, h => by
    change Nat.pair (nod x k) (x k) + 1 = Nat.pair (nod y k) (y k) + 1
    rw [nod_congr fun i hi => h i (hi.trans (Nat.lt_succ_self k)), h k (Nat.lt_succ_self k)]

/-- Two branches with a common node. -/
theorem Pz_br_sub_le (x y : ↥(Brs S)) {k : ℕ} (h : nod x k = nod y k) (v : ell2) :
    ‖Pz (Un.br x : Un L ↥(Brs S)) v - Pz (Un.br y : Un L ↥(Brs S)) v‖ ≤ 2 * er (el L S) (bt (nod x k)) v := by
  have h1 := rate_Ps (el L S) (brs L x) (brI_birth L S x k) v
  have h2 : ∀ t, ∀ ht : nod y k = t, ‖Pz (Un.br y : Un L ↥(Brs S)) v -
      pp (el L S) (bt t) (lab L S (bt t) t le_rfl false) v‖ ≤ er (el L S) (bt t) v := by
    rintro t rfl
    exact rate_Ps (el L S) (brs L y) (brI_birth L S y k) v
  have h3 := h2 _ h.symm
  have h4 := norm_sub_le (Ps (el L S) (brs L x) v - pp (el L S) (bt (nod x k)) (lab L S _ (nod x k) le_rfl false) v)
    (Pz (Un.br y : Un L ↥(Brs S)) v - pp (el L S) (bt (nod x k)) (lab L S _ (nod x k) le_rfl false) v)
  rw [sub_sub_sub_cancel_right] at h4
  exact h4.trans (by linarith)

/-- **Continuity.** -/
theorem continuous_Pz (v : ell2) : Continuous fun x : ↥(Brs S) => Pz (Un.br x : Un L ↥(Brs S)) v := by
  refine continuous_iff_continuousAt.2 fun x => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := ((tendsto_er (el L S) v).eventually_lt_const (half_pos hε)).exists_forall_of_atTop
  have h1 : ∀ᶠ y : ↥(Brs S) in 𝓝 x, ∀ i ∈ Finset.range N, (y : ℕ → ℕ) i = (x : ℕ → ℕ) i :=
    (Finset.eventually_all _).2 fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).continuousAt.eventually_mem
        ((isOpen_discrete {(x : ℕ → ℕ) i}).mem_nhds rfl)
  filter_upwards [h1] with y hy
  rw [dist_eq_norm, norm_sub_rev]
  have h2 : nod x N = nod y N := nod_congr fun i hi => (hy i (Finset.mem_range.2 hi)).symm
  have h3 := Pz_br_sub_le (L := L) x y h2 v
  have h4 := hN _ (le_bt_nod x N)
  linarith

/-! ### Limits of branches -/

/-- The compression of the projection of a branch. -/
theorem cmp_br (x : ↥(Brs S)) {m t : ℕ} (h : rho x m = t) (ht : bt t < m) :
    Cmp L S (Pz (Un.br x : Un L ↥(Brs S))) m t ht.le := fun u y => by
  have h1 := tendsto_Ps (el L S) (brs L x) (io (el L S) m u)
  refine le_of_tendsto (((tendsto_const_nhds (x := io (el L S) m y)).inner h1).sub_const _).norm ?_
  filter_upwards [eventually_gt_atTop m] with N hN
  obtain ⟨β, hβ⟩ := mem_brs ((brs L x).b_mem N)
  rw [hβ]
  exact cmp_lab hN (bt_rho_le x N) β (good_rho x.2 N) ((rn_rho x hN.le).trans h) ht u y

/-- **Limits of branches** are branches. -/
theorem lim_branch {U : Ultrafilter ↥(Brs S)} {z : Un L ↥(Brs S)}
    (h : ∀ v, Tendsto (fun x => Pz (Un.br x : Un L ↥(Brs S)) v) (U : Filter ↥(Brs S)) (𝓝 (Pz z v))) :
    ∃ x₀, z = Un.br x₀ ∧ (U : Filter ↥(Brs S)) ≤ 𝓝 x₀ := by
  -- the nodes at the time `m`, by means of a late node of the branch
  have key : (∃ r n₀, FinInv.Tree.Good S r ∧ ∀ m ≥ n₀, ∀ᶠ x : ↥(Brs S) in (U : Filter ↥(Brs S)), rho x m = r) ∨
      ∃ y ∈ Brs S, ∀ m, ∀ᶠ x : ↥(Brs S) in (U : Filter ↥(Brs S)), rho x m = rho y m := by
    choose ρ r1 hρ using fun m => node_const U (fun x : ↥(Brs S) => rho x m) m
    have hρ' : ∀ m, ∀ᶠ x : ↥(Brs S) in (U : Filter ↥(Brs S)), rho x m = ρ m := fun m =>
      (hρ m).mono fun x hx => (rn_of_le (bt_rho_le x m)).symm.trans hx
    have r2 : ∀ m m', m ≤ m' → rn m (ρ m') = ρ m := fun m m' hm => by
      obtain ⟨x, hx, hx'⟩ := ((hρ' m).and (hρ' m')).exists
      rw [← hx', rn_rho x hm, hx]
    have r3 : ∀ m, FinInv.Tree.Good S (ρ m) := fun m => by
      obtain ⟨x, hx⟩ := (hρ' m).exists
      exact hx ▸ good_rho x.2 m
    rcases node_seq r1 r2 r3 with ⟨r, n₀, hr⟩ | ⟨y, hy, hyρ⟩
    · refine Or.inl ⟨r, n₀, hr n₀ le_rfl ▸ r3 n₀, fun m hm => ?_⟩
      rw [← hr m hm]
      exact hρ' m
    · refine Or.inr ⟨y, hy, fun m => ?_⟩
      rw [← hyρ m]
      exact hρ' m
  rcases key with ⟨t, n₀, ht, h1⟩ | ⟨y, hy, h1⟩
  · -- one node for all large `m`
    exfalso
    have hcmp : ∀ m ≥ n₀, ∀ hm : bt t < m, ∀ᶠ x : ↥(Brs S) in (U : Filter ↥(Brs S)),
        Cmp L S (Pz (Un.br x : Un L ↥(Brs S))) m t hm.le := fun m hm hm' => (h1 m hm).mono fun x hx => cmp_br x hx hm'
    have h2 : ∀ v, Pz z v = 0 := fun v => by
      have h3 := h (Pz z v)
      rw [show Pz z (Pz z v) = Pz z v from Ps_idem (el L S) (thr z) v] at h3
      exact both_zero (fun x u => norm_Ps_le (el L S) (brs L x) u) h3 ht hcmp
    obtain ⟨m, hm, hm'⟩ : ∃ m, n₀ ≤ m ∧ bt t < m := ⟨n₀ + bt t + 1, by omega, by omega⟩
    -- a vector of the block `((t, false), ⊥)`
    obtain ⟨a, ha⟩ : ∃ a, a = lab L S m t hm'.le false := ⟨_, rfl⟩
    have hab : a ≠ ⊥ := fun h3 => Un.br_ne_bot (L := L) (V := Vt m) _ (ha.symm.trans h3)
    obtain ⟨u, hu⟩ : ∃ u, u = ((gl L S).lv m).v ⟨(a, ⊥), fun h3 => hab (le_bot_iff.1 h3)⟩ := ⟨_, rfl⟩
    have hu0 : u ≠ 0 := hu ▸ FinInv.Tree.vec_ne (R := gl L S) m _
    have h3 : sp (gl L S) m (sgn m) a u = u := by
      refine selProj_of_mem _ (lower_le_sel _ _ _ fun p hp => ?_)
      rw [hu, IsLevel.pr_v, ite_eq_right]
      rintro rfl
      exact hp (le_refl a)
    have h4 : ∀ᶠ x : ↥(Brs S) in (U : Filter ↥(Brs S)), 1 / 4 * ‖u‖ ^ 2 ≤
        (inner ℂ (io (el L S) m u) (Pz (Un.br x : Un L ↥(Brs S)) (io (el L S) m u)) : ℂ).re := by
      filter_upwards [hcmp m hm hm'] with x hx
      have h5 := (abs_le.1 (hx.re u)).1
      rw [← ha, h3] at h5
      have h6 : (gl L S).lam m ≤ (1 / 2) ^ (m + 6) := (gl L S).pow m
      have h7 : (1 / 2 : ℝ) ^ (m + 6) ≤ 1 / 16 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 4 ≤ m + 6 by omega)).trans (by norm_num)
      have h8 := mul_le_mul_of_nonneg_right (h6.trans h7) (sq_nonneg ‖u‖)
      have h9 := sq_nonneg ‖sp (gl L S) m (sgn m) (lab L S m t hm'.le true) u‖
      linarith
    have h5 := (Complex.continuous_re.tendsto _).comp
      ((tendsto_const_nhds (x := io (el L S) m u)).inner (h (io (el L S) m u)))
    rw [h2, inner_zero_right, Complex.zero_re] at h5
    have h6 := ge_of_tendsto h5 h4
    have h7 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu0) 2
    linarith
  · -- a branch
    have h2 : (U : Filter ↥(Brs S)) ≤ 𝓝 ⟨y, hy⟩ := by
      refine tendsto_id'.1 (tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => ?_))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1 (bt (nod y (i + 1)))] with x hx
      rw [rho_birth] at hx
      obtain ⟨j, hj⟩ := exists_rn_nod x (bt (nod y (i + 1))) (bt (nod y (i + 1)))
      have h3 : nod y (i + 1) = nod x j := hx.symm.trans hj
      exact (nod_inj h3).2 i (Nat.lt_succ_self i)
    refine ⟨⟨y, hy⟩, ?_, h2⟩
    have h3 : ∀ v, Pz z v = Pz (Un.br ⟨y, hy⟩ : Un L ↥(Brs S)) v := fun v =>
      tendsto_nhds_unique (h v) (((continuous_Pz (L := L) v).tendsto _).mono_left h2)
    have h4 : Hz z = Hz (Un.br ⟨y, hy⟩ : Un L ↥(Brs S)) := Submodule.ext fun v => by rw [mem_Hz, mem_Hz, h3]
    exact le_antisymm (Hz_le_iff.1 h4.le) (Hz_le_iff.1 h4.ge)

/-- **Convergence** in `Lat T` for the strong operator topology. -/
theorem tendsto_strong {T : ell2 →L[ℂ] ell2} {ι : Type} {U : Filter ι} {f : ι → ↥(Lat T)} {N : ↥(Lat T)} :
    Tendsto f U (@nhds _ (strongLat T) N) ↔ ∀ v, Tendsto (fun k => latProj (f k) v) U (𝓝 (latProj N v)) := by
  have h : @nhds _ (strongLat T) N =
      comap (fun (N : ↥(Lat T)) (x : ell2) => latProj N x) (𝓝 fun x => latProj N x) := nhds_induced _ _
  rw [h, tendsto_comap_iff, tendsto_pi_nhds]
  exact Iff.rfl

/-- **The closed embedding** of the branches. -/
theorem closedEmbedding :
    @IsClosedEmbedding ↥(Brs S) ↥(Lat (fL L S)) _ (strongLat (fL L S)) (fun x => isoZ (Un.br x : Un L ↥(Brs S))) := by
  let _ := strongLat (fL L S)
  have hc : Continuous fun x : ↥(Brs S) => (isoZ (Un.br x : Un L ↥(Brs S))) := by
    refine continuous_iff_continuousAt.2 fun x => tendsto_strong.2 fun v => ?_
    simp only [latProj_isoZ]
    exact (continuous_Pz v).tendsto x
  have hp : IsProperMap fun x : ↥(Brs S) => (isoZ (Un.br x : Un L ↥(Brs S))) := by
    refine isProperMap_iff_ultrafilter.2 ⟨hc, fun U N hN => ?_⟩
    obtain ⟨z, rfl⟩ := isoZ.surjective N
    have h2 := tendsto_strong.1 hN
    simp only [latProj_isoZ] at h2
    obtain ⟨x₀, rfl, h3⟩ := lim_branch h2
    exact ⟨x₀, rfl, h3⟩
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hc
    (fun x y h => Un.br_inj (isoZ.injective h)) hp.isClosedMap

/-- **Part (a).** -/
theorem partA (S : ℕ → Bool) : PartA (fL L S) (isoZ (L := L) (S := S)) := ⟨closedEmbedding, fun _ _ h => gap h⟩

end FinInv.TreeL
