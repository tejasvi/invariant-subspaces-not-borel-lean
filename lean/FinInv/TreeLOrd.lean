import FinInv.TreeLBr
import FinInv.GenLMeet

/-!
# The subspaces of the elements of `L ⊔ [S]` and their order

The notation is that of `FinInv/TreeLBr.lean`. Let `Z = Un L (Brs S)` be the disjoint union of `L` and the set of the
infinite branches of `S`. This belongs to T. S. Tomar, "Operators with invariant subspaces do not form a Borel set",
Propositions 6.1 and 6.2.

* `thr z`: the thread of `z ∈ Z`. `Hz z`: its subspace, a closed invariant subspace of the operator `fL L S`
  (`Hz_mem_Lat`). `Pz z`: the projection onto it.
* `disj`: if `z, z' ∈ Z` are not comparable and at least one of them is a branch, then `a ∧ a' = ⊥` and `a ∨ a' = ⊤`
  for all labels `a`, `a'` of `z` and `z'` at all late times.
* `Hz_mono`, `Hz_inf`, `Pz_sup`: the map `z ↦ Hz z` preserves the order, the infima, and the suprema in the form that
  a vector that is orthogonal to `Hz z` and `Hz z'` is orthogonal to `Hz (z ⊔ z')`. For two elements of `L` this is
  the theory of `FinInv/GenThread.lean`, and otherwise it follows from `disj` and `FinInv/GenLMeet.lean`.
* `gap`: if `z < z'`, then the orthogonal complement of `Hz z` in `Hz z'` has infinite dimension. `Hz_le_iff`: so
  `Hz z ≤ Hz z'` if and only if `z ≤ z'`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.TreeL

open ISP ISP.Base41 FinInv.Base0 FinInv.Q81 FinInv.CompLat FinInv.Gen FinInv.FinHt Classical Polynomial Filter Topology

variable {L : Type} [Lattice L] [BoundedOrder L] [Nontrivial L] [Fintype L] {S : ℕ → Bool}

/-- The thread of an element. -/
noncomputable def thr : Un L ↥(Brs S) → ST (gl L S)
  | Un.el a => els L S a
  | Un.br x => brs L x

/-- **The projection** for an element. -/
noncomputable def Pz (z : Un L ↥(Brs S)) : ell2 →L[ℂ] ell2 := Ps (el L S) (thr z)

/-- **The subspace** of an element. -/
noncomputable def Hz (z : Un L ↥(Brs S)) : Submodule ℂ ell2 := Hs (el L S) (thr z)

theorem mem_Hz {z : Un L ↥(Brs S)} {v : ell2} : v ∈ Hz z ↔ Pz z v = v := Iff.rfl

theorem mem_Hz_orth {z : Un L ↥(Brs S)} {v : ell2} : v ∈ (Hz z)ᗮ ↔ Pz z v = 0 := mem_Hs_orth (el L S)

theorem Hz_mem_Lat (z : Un L ↥(Brs S)) : Hz z ∈ Lat (fL L S) := Hs_mem_Lat (el L S) (thr z)

/-- The labels of a branch at the time `n` are labels of its node at this time. -/
theorem mem_brs {x : ↥(Brs S)} {n : ℕ} {a : (gl L S).P n} (ha : a ∈ (brs L x).I n) :
    ∃ β, a = lab L S n (rho x n) (bt_rho_le x n) β := by
  obtain ⟨β, -, h⟩ := ha
  exact ⟨β, h⟩

/-- **Elements that are not comparable.** -/
theorem disj {z z' : Un L ↥(Brs S)} (h1 : ¬ z ≤ z') (h2 : ¬ z' ≤ z) (h : ∀ a b, z = Un.el a → z' ≠ Un.el b) :
    ∃ T, ∀ n ≥ T, ∀ a ∈ (thr z).I n, ∀ b ∈ (thr z').I n, a ⊓ b = ⊥ ∧ a ⊔ b = ⊤ := by
  have key : ∀ (n t : ℕ) (ht : bt t ≤ n) (β : Bool) (c : (gl L S).P n), c ≠ lab L S n t ht β → c ≠ ⊥ → c ≠ ⊤ →
      lab L S n t ht β ⊓ c = ⊥ ∧ lab L S n t ht β ⊔ c = ⊤ := fun n t ht β c hc hb hT =>
    ⟨Un.br_inf (L := L) (V := Vt n) hc hT, Un.br_sup (L := L) (V := Vt n) hc hb⟩
  have hne : ∀ (n t : ℕ) (ht : bt t ≤ n) (β : Bool) (a : L), ell L S n a ≠ lab L S n t ht β := fun n t ht β a he =>
    nomatch (show (Un.el a : Un L (Vt n)) = Un.br (⟨t, ht⟩, β) from he)
  have hel : ∀ (n : ℕ) (a : L) (x : ↥(Brs S)), ¬ (Un.el a : Un L ↥(Brs S)) ≤ Un.br x →
      ¬ (Un.br x : Un L ↥(Brs S)) ≤ Un.el a → ell L S n a ≠ ⊥ ∧ ell L S n a ≠ ⊤ := fun n a x k1 k2 =>
    ⟨fun he => k1 (Un.el_le_br.2 (Un.el_inj (V := Vt n) he)), fun he => k2 (Un.br_le_el.2 (Un.el_inj (V := Vt n) he))⟩
  rcases z with a | x
  · rcases z' with b | x
    · exact absurd rfl (h a b rfl)
    · refine ⟨0, fun n _ c hc c' hc' => ?_⟩
      obtain ⟨β, rfl⟩ := mem_brs hc'
      obtain rfl : c = ell L S n a := hc
      have h3 := key n _ (bt_rho_le x n) β (ell L S n a) (hne _ _ _ _ _) (hel n a x h1 h2).1 (hel n a x h1 h2).2
      rwa [inf_comm, sup_comm]
  · rcases z' with b | y
    · refine ⟨0, fun n _ c hc c' hc' => ?_⟩
      obtain ⟨β, rfl⟩ := mem_brs hc
      obtain rfl : c' = ell L S n b := hc'
      exact key n _ (bt_rho_le x n) β (ell L S n b) (hne _ _ _ _ _) (hel n b x h2 h1).1 (hel n b x h2 h1).2
    · have hxy : (x : ℕ → ℕ) ≠ y := fun he => h1 (Un.br_le_br.2 (Subtype.ext he))
      obtain ⟨T, hT⟩ := exists_ne hxy
      refine ⟨T, fun n hn c hc c' hc' => ?_⟩
      obtain ⟨β, rfl⟩ := mem_brs hc
      obtain ⟨β', rfl⟩ := mem_brs hc'
      refine key n _ (bt_rho_le x n) β _ (fun he => hT n hn ?_) (Un.br_ne_bot (L := L) (V := Vt n) _)
        (Un.br_ne_top (L := L) (V := Vt n) _)
      have h3 := Un.br_inj (L := L) (V := Vt n) he
      exact (congrArg (fun v : Vt n => (v.1 : ℕ)) h3).symm

/-- The labels of comparable elements. -/
theorem labels_le {z z' : Un L ↥(Brs S)} (h : z < z') (n : ℕ) :
    ∀ a ∈ (thr z).I n, ∀ b ∈ (thr z').I n, a ≤ b := by
  intro c hc c' hc'
  rcases z with a | x
  · rcases z' with b | y
    · obtain rfl : c = ell L S n a := hc
      obtain rfl : c' = ell L S n b := hc'
      have h3 : a ≤ b := Un.el_le.1 h.le
      exact show (Un.el a : Un L (Vt n)) ≤ Un.el b from Un.el_le.2 h3
    · obtain rfl : c = ell L S n a := hc
      rw [Un.el_le_br.1 h.le]
      exact bot_le
  · rcases z' with b | y
    · obtain rfl : c' = ell L S n b := hc'
      rw [Un.br_le_el.1 h.le]
      exact le_top
    · exact absurd (congrArg Un.br (Un.br_le_br.1 h.le)) h.ne

/-- **Times with one label** for both elements. -/
theorem exists_sing {z z' : Un L ↥(Brs S)} (h : z < z') (N : ℕ) :
    ∃ n ≥ N, ∃ a b, (thr z).I n = {a} ∧ (thr z').I n = {b} ∧ a < b := by
  have key : ∃ n ≥ N, ∃ a b, (thr z).I n = {a} ∧ (thr z').I n = {b} ∧ a ≠ b := by
    rcases z with a | x
    · rcases z' with b | y
      · exact ⟨N, le_rfl, ell L S N a, ell L S N b, rfl, rfl, fun he =>
          h.ne (congrArg Un.el (Un.el_inj (V := Vt N) he))⟩
      · obtain ⟨n, hn, q, hq⟩ := (brs L y).sing N
        refine ⟨n, hn, ell L S n a, q, rfl, hq, fun he => ?_⟩
        obtain ⟨β, hβ⟩ := mem_brs (show q ∈ (brs L y).I n by rw [hq]; exact Set.mem_singleton _)
        exact nomatch (show (Un.el a : Un L (Vt n)) = Un.br (⟨_, bt_rho_le y n⟩, β) from he.trans hβ)
    · rcases z' with b | y
      · obtain ⟨n, hn, q, hq⟩ := (brs L x).sing N
        refine ⟨n, hn, q, ell L S n b, hq, rfl, fun he => ?_⟩
        obtain ⟨β, hβ⟩ := mem_brs (show q ∈ (brs L x).I n by rw [hq]; exact Set.mem_singleton _)
        exact nomatch (show (Un.el b : Un L (Vt n)) = Un.br (⟨_, bt_rho_le x n⟩, β) from he.symm.trans hβ)
      · exact absurd (congrArg Un.br (Un.br_le_br.1 h.le)) h.ne
  obtain ⟨n, hn, a, b, ha, hb, hab⟩ := key
  have h1 : a ∈ (thr z).I n := by rw [ha]; exact Set.mem_singleton _
  have h2 : b ∈ (thr z').I n := by rw [hb]; exact Set.mem_singleton _
  exact ⟨n, hn, a, b, ha, hb, lt_of_le_of_ne (labels_le h n a h1 b h2) hab⟩

/-! ### Elements of `L` -/

/-- An element of `L` as a thread in the sense of `FinInv/GenThread.lean`. -/
noncomputable def tha (S : ℕ → Bool) (a : L) : Thr (gl L S) := ⟨0, fun n => ell L S n a, fun _ _ _ => rfl⟩

theorem Pz_el (a : L) (v : ell2) : Pz (Un.el a : Un L ↥(Brs S)) v = Pt (el L S) (tha S a) v :=
  tendsto_nhds_unique (tendsto_Ps_of (el L S) (els L S a) (s := fun n => ell L S n a) (fun _ => rfl) v)
    (tendsto_Pt (el L S) (tha S a) v)

theorem Pz_bot (v : ell2) : Pz (⊥ : Un L ↥(Brs S)) v = 0 :=
  (Pz_el ⊥ v).trans (Pt_bot (el L S) (Eventually.of_forall fun _ => rfl) v)

theorem Pz_top (v : ell2) : Pz (⊤ : Un L ↥(Brs S)) v = v :=
  (Pz_el ⊤ v).trans (Pt_top (el L S) (Eventually.of_forall fun _ => rfl) v)

/-! ### The order -/

theorem Hz_mono {z z' : Un L ↥(Brs S)} (h : z ≤ z') : Hz z ≤ Hz z' := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact Hs_mono (el L S) (Eventually.of_forall fun n => labels_le h n)

/-- **Infima.** -/
theorem Hz_inf {z z' : Un L ↥(Brs S)} {v : ell2} (h1 : v ∈ Hz z) (h2 : v ∈ Hz z') : v ∈ Hz (z ⊓ z') := by
  by_cases h3 : z ≤ z'
  · rwa [inf_eq_left.2 h3]
  by_cases h4 : z' ≤ z
  · rwa [inf_eq_right.2 h4]
  by_cases h : ∀ a b, z = Un.el a → z' ≠ Un.el b
  · obtain ⟨T, hT⟩ := disj h3 h4 h
    rw [inf_zero (el L S) (θ := thr z) (η := thr z') (fun n hn a ha b hb => (hT n hn a ha b hb).1) h1 h2]
    exact Submodule.zero_mem _
  · push Not at h
    obtain ⟨a, b, rfl, rfl⟩ := h
    have h5 := (mem_Ht (el L S)).2 ((Pz_el a v).symm.trans (mem_Hz.1 h1))
    have h6 := (mem_Ht (el L S)).2 ((Pz_el b v).symm.trans (mem_Hz.1 h2))
    have h7 := Ht_inf (el L S) (θ := tha S a) (η := tha S b) (χ := tha S (a ⊓ b))
      (Eventually.of_forall fun _ => rfl) h5 h6
    change Pz (Un.el (a ⊓ b)) v = v
    exact (Pz_el (a ⊓ b) v).trans ((mem_Ht (el L S)).1 h7)

/-- **Suprema.** -/
theorem Pz_sup {z z' : Un L ↥(Brs S)} {w : ell2} (h1 : Pz z w = 0) (h2 : Pz z' w = 0) : Pz (z ⊔ z') w = 0 := by
  by_cases h3 : z ≤ z'
  · rwa [sup_eq_right.2 h3]
  by_cases h4 : z' ≤ z
  · rwa [sup_eq_left.2 h4]
  by_cases h : ∀ a b, z = Un.el a → z' ≠ Un.el b
  · obtain ⟨T, hT⟩ := disj h3 h4 h
    rw [sup_zero (el L S) (θ := thr z) (η := thr z') (fun n hn a ha b hb => (hT n hn a ha b hb).2) h1 h2, map_zero]
  · push Not at h
    obtain ⟨a, b, rfl, rfl⟩ := h
    change Pz (Un.el (a ⊔ b)) w = 0
    exact (Pz_el (a ⊔ b) w).trans (Pt_sup (el L S) (θ := tha S a) (η := tha S b) (χ := tha S (a ⊔ b))
      (Eventually.of_forall fun _ => rfl) ((Pz_el a w).symm.trans h1) ((Pz_el b w).symm.trans h2))

/-- **The gaps.** -/
theorem gap {z z' : Un L ↥(Brs S)} (h : z < z') : ¬ FiniteDimensional ℂ ↥(Hz z' ⊓ (Hz z)ᗮ) :=
  infinite_dim_ST (el L S) (le_d L S) (Eventually.of_forall fun n => labels_le h n) (exists_sing h)

/-- **The order** of the subspaces. -/
theorem Hz_le_iff {z z' : Un L ↥(Brs S)} : Hz z ≤ Hz z' ↔ z ≤ z' := by
  refine ⟨fun h => ?_, Hz_mono⟩
  by_contra hcon
  have h1 : z ⊓ z' < z := lt_of_le_of_ne inf_le_left fun he => hcon (inf_eq_left.1 he)
  refine gap h1 ?_
  have h2 : Hz z ⊓ (Hz (z ⊓ z'))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    have h3 := mem_Hz.1 (Hz_inf hv.1 (h hv.1))
    rw [mem_Hz_orth.1 hv.2] at h3
    exact h3.symm
  rw [h2]
  infer_instance

end FinInv.TreeL
