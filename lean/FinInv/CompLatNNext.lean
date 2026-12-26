import FinInv.SpecCompLatN
import FinInv.CompLatNEnd

/-!
# One step of the construction, with the part on commuting operators

`next2 : stmt_next2` (`FinInv/SpecCompLatN.lean`): **Proposition 4.6**, (a) to (e), of T. S. Tomar, "Compact lattices of
invariant subspaces", version 3. The level `E` that `next` returns (`FinInv/CompLatNext.lean`) is replaced by
`W ⊕ W ⊕ E` with the operator `Sn` of `FinInv/CompLatNSpace.lean`.

The order of the choices: first the level `E` with the isometry `V`, the constant `C` of (b) and the number `μ` of (d);
then `t₁`, which has to be small only for (a) and for the norm of the new operator; then `t`, small in comparison with
all these numbers and with `t₁`. Parts (a) to (d) are `add_a` to `add_d` in `FinInv/CompLatNParts.lean`, part (e) is
`comm_e` in `FinInv/CompLatNEnd.lean`.

* `exists_numbers`: the choice of `t₁` and `t`.
* `nl`, `nV`, `nr`: the new level, isometry and orthonormal family. `PB`, `PC`, `PD`, `PE`: the parts (b) to (e) for
  given data; `form_a` to `form_e`: they hold for the new level.
* `next_of_next2`: the statement contains `stmt_next`.
-/

set_option linter.unusedSectionVars false

namespace FinInv.CompLat

open Polynomial FinInv.Base0 FinInv.Q81 ISP.Base41 Classical

/-- A positive number below five positive numbers. -/
theorem exists_pos_le₅' {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    ∃ x : ℝ, 0 < x ∧ x ≤ a ∧ x ≤ b ∧ x ≤ c ∧ x ≤ d ∧ x ≤ e :=
  ⟨min (min (min a b) (min c d)) e, lt_min (lt_min (lt_min ha hb) (lt_min hc hd)) he,
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), min_le_right _ _⟩

/-- A number `t > 0` with `A_i t ≤ B_i` for five given pairs. -/
theorem exists_t {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : ℝ} (a₁ : 0 ≤ A₁) (a₂ : 0 ≤ A₂) (a₃ : 0 ≤ A₃) (a₄ : 0 ≤ A₄)
    (a₅ : 0 ≤ A₅) (b₁ : 0 < B₁) (b₂ : 0 < B₂) (b₃ : 0 < B₃) (b₄ : 0 < B₄) (b₅ : 0 < B₅) :
    ∃ t : ℝ, 0 < t ∧ A₁ * t ≤ B₁ ∧ A₂ * t ≤ B₂ ∧ A₃ * t ≤ B₃ ∧ A₄ * t ≤ B₄ ∧ A₅ * t ≤ B₅ := by
  obtain ⟨t, ht, h1, h2, h3, h4, h5⟩ := exists_pos_le₅' (div_pos b₁ (by linarith : 0 < A₁ + 1))
    (div_pos b₂ (by linarith : 0 < A₂ + 1)) (div_pos b₃ (by linarith : 0 < A₃ + 1))
    (div_pos b₄ (by linarith : 0 < A₄ + 1)) (div_pos b₅ (by linarith : 0 < A₅ + 1))
  have key : ∀ {A B : ℝ}, 0 ≤ A → t ≤ B / (A + 1) → A * t ≤ B := fun {A B} hA h => by
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  exact ⟨t, ht, key a₁ h1, key a₂ h2, key a₃ h3, key a₄ h4, key a₅ h5⟩

/-- A bound for the sums in `add_d`. -/
theorem exists_K {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {S : E →L[ℂ] E} {v : I → E} {d : ℕ} (h : IsLevel S v d) : ∃ K : ℝ, 0 ≤ K ∧ ∀ G ∈ h.WW 2,
      ∃ g : I → ℂ[X], (∀ p, X ^ 2 ∣ g p) ∧ (∑ p, wt (g p) * ‖h.pr p‖ ≤ K) ∧ G = ∑ p, aeval S (g p) * h.pr p := by
  obtain ⟨c₀, hc₀, h1⟩ := exists_coeff h
  refine ⟨∑ p, d * (d * c₀) * ‖h.pr p‖, Finset.sum_nonneg fun p _ => by positivity, fun G hG => ?_⟩
  obtain ⟨g, g1, g2, g3, -⟩ := h1 G hG
  exact ⟨g, g1, Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (g2 p) (norm_nonneg _), g3⟩

/-- The level with the additional summand. -/
noncomputable def nl {I : Type} [Fintype I] [DecidableEq I] (L : Lv I) {t₁ t : ℝ}
    (h' : IsLevel (Sn L.S L.v t₁ t) (fun i => mk (bw t i) 0 0) (L.d + 2)) : Lv I :=
  { E := NSp I L.E, S := Sn L.S L.v t₁ t, v := fun i => mk (bw t i) 0 0, d := L.d + 2, lev := h' }

theorem comb_nl {I : Type} [Fintype I] [DecidableEq I] (L : Lv I) {t₁ t : ℝ}
    (h' : IsLevel (Sn L.S L.v t₁ t) (fun i => mk (bw t i) 0 0) (L.d + 2)) (b₀ b₁ : ℂ) (g : I → ℂ[X]) :
    comb (nl L h') b₀ b₁ g = dd L.S t₁ t h' b₀ b₁ g := by
  unfold comb dd
  rfl

/-- Part (e) in the form of the statement. -/
theorem part_e {I : Type} [Fintype I] [DecidableEq I] (L : Lv I) {t₁ t ε : ℝ}
    (h' : IsLevel (Sn L.S L.v t₁ t) (fun i => mk (bw t i) 0 0) (L.d + 2)) {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (V : F →ₗᵢ[ℂ] L.E)
    (h : ∀ D : NSp I L.E →L[ℂ] NSp I L.E, ‖D‖ ≤ 1 → D * Sn L.S L.v t₁ t = Sn L.S L.v t₁ t * D →
      (∀ G ∈ h'.WW 2, D * G = G * D) → ∃ (b₀ b₁ : ℂ) (g : I → ℂ[X]), (∀ q, X ^ 2 ∣ g q) ∧
        ‖dd L.S t₁ t h' b₀ b₁ g‖ ≤ 1 + ε ∧ ∀ x, ‖D (en x) - dd L.S t₁ t h' b₀ b₁ g (en x)‖ ≤ ε * ‖x‖) :
    ∀ D : (nl L h').E →L[ℂ] (nl L h').E, ‖D‖ ≤ 1 → D * (nl L h').S = (nl L h').S * D →
      (∀ G ∈ (nl L h').lev.WW 2, D * G = G * D) → ∃ (b₀ b₁ : ℂ) (g : I → ℂ[X]), (∀ p, X ^ 2 ∣ g p) ∧
        ‖comb (nl L h') b₀ b₁ g‖ ≤ 1 + ε ∧
          ∀ x, ‖D ((en (I := I)).comp V x) - comb (nl L h') b₀ b₁ g ((en (I := I)).comp V x)‖ ≤ ε * ‖x‖ := by
  intro D hD hDS hDJ
  obtain ⟨b₀, b₁, g, g1, g2, g3⟩ := h D hD hDS hDJ
  refine ⟨b₀, b₁, g, g1, ?_, fun x => ?_⟩
  · rw [comb_nl]
    exact g2
  · have h2 := g3 (V x)
    rw [V.norm_map] at h2
    rw [comb_nl]
    exact h2

/-- **The choice of `t₁` and `t`.** The number `u` is a bound for the norm of `T`. -/
theorem exists_numbers {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {S : E →L[ℂ] E} (v : I → E) (hS : ‖S‖ < 1) {δ C K Kₑ m ε : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hKₑ : 0 ≤ Kₑ) (hm : 0 < m) (hε : 0 < ε) : ∃ t₁ t u : ℝ, 0 < t₁ ∧ t₁ ≤ 1 ∧ 0 < t ∧ ‖Tn v t‖ ≤ u ∧
      ‖Sn S v t₁ t‖ < 1 ∧ t₁ + u ≤ δ / 4 ∧ C * (2 * u) ≤ δ / 8 ∧ K * (2 * u) ≤ 1 ∧ K * (2 * u) ≤ m ∧
        Kₑ * (t + t / t₁ + u + u / t₁) ≤ ε := by
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = 2 * ∑ i, ‖v i‖ := ⟨_, rfl⟩
  have hC₃0 : 0 ≤ C₃ := by
    rw [hC₃]
    positivity
  obtain ⟨s, hs⟩ : ∃ s, s = ‖S‖ := ⟨_, rfl⟩
  have hS' : 0 < 1 - s := by linarith
  obtain ⟨t₁, ht₁, c1, c2, c3, -, -⟩ := exists_pos_le₅' one_pos (show 0 < δ / 8 by positivity)
    (show 0 < (1 - s) / 4 by positivity) one_pos one_pos
  obtain ⟨t, ht0, e1, e2, e3, e4, e5⟩ := exists_t hC₃0 hC₃0 (show 0 ≤ C * (2 * C₃) by positivity)
    (show 0 ≤ K * (2 * C₃) by positivity) (show 0 ≤ Kₑ * (1 + 1 / t₁ + C₃ + C₃ / t₁) by positivity)
    (show 0 < δ / 8 by positivity) (show 0 < (1 - s) / 4 by positivity) (show 0 < δ / 8 by positivity)
    (lt_min one_pos hm) hε
  have hT : ‖Tn v t‖ ≤ C₃ * t := by
    rw [hC₃]
    exact norm_Tn_le v t ht0
  have e4' : K * (2 * (C₃ * t)) ≤ min 1 m := by
    refine le_trans (le_of_eq ?_) e4
    ring
  refine ⟨t₁, t, C₃ * t, ht₁, c1, ht0, hT, ?_, by linarith, by linarith, e4'.trans (min_le_left _ _),
    e4'.trans (min_le_right _ _), ?_⟩
  · have h1 := norm_le_norm_add_norm_sub (cj (en (I := I)) S) (Sn S v t₁ t)
    have h2 := norm_cj_le (en (I := I) (E := E)) S
    have h3 := norm_Sn_sub_le (S := S) ht₁.le hT
    rw [norm_sub_rev] at h1
    rw [← hs] at h2
    linarith
  · refine le_trans (le_of_eq ?_) e5
    ring

/-- Part (d), for the vectors `v₀` and `w₀` of `E`. -/
theorem part_d_n {P : Type} [Lattice P] [BoundedOrder P] [Fintype P] (L : Lv (Om P)) {t₁ t u : ℝ}
    (h' : IsLevel (Sn L.S L.v t₁ t) (fun i => mk (bw t i) 0 0) (L.d + 2)) (ht₁ : 0 ≤ t₁) (ht₁' : t₁ ≤ 1) (ht : 0 < t)
    (hT : ‖Tn L.v t‖ ≤ u) {K : ℝ} (hK : ∀ G ∈ L.lev.WW 2, ∃ g : Om P → ℂ[X], (∀ p, X ^ 2 ∣ g p) ∧
      (∑ p, wt (g p) * ‖L.lev.pr p‖ ≤ K) ∧ G = ∑ p, aeval L.S (g p) * L.lev.pr p) {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hu1 : K * (2 * u) ≤ 1) (hu2 : K * (2 * u) ≤ μ * ε ^ 2 / 2) {R c : ℝ} {v₀ w₀ : L.E}
    (hd : ∀ x y : L.E, ‖x‖ ≤ 1 / ε → ‖y‖ ≤ 1 / ε → ‖x - v₀‖ ≤ R → ‖y - w₀‖ ≤ R →
      (∀ a : P, (∀ g ∈ bl L.lev (Sel false a), c ≤ ‖v₀ - g‖) ∨
        ∀ g, (∀ u ∈ bl L.lev (Sel true a), inner ℂ g u = 0) → c ≤ ‖w₀ - g‖) →
      ∃ G ∈ L.lev.WW 2, μ ≤ (inner ℂ y (G x)).re) {x y : NSp (Om P) L.E} (hx : ‖x‖ ≤ 1 / ε) (hy : ‖y‖ ≤ 1 / ε)
    (hxv : ‖x - en v₀‖ ≤ R) (hyw : ‖y - en w₀‖ ≤ R) (hsep : ∀ a : P, (∀ g ∈ bl h' (Sel false a), c ≤ ‖en v₀ - g‖) ∨
        ∀ g, (∀ u ∈ bl h' (Sel true a), inner ℂ g u = 0) → c ≤ ‖en w₀ - g‖) :
    ∃ G ∈ h'.WW 2, μ / 4 ≤ (inner ℂ y (G x)).re := by
  refine add_d L.lev h' ht₁ ht₁' ht hT hK hε hu1 hu2 hx hy hμ (hd x.snd y.snd ((norm_parts_le x).2.2.trans hx)
    ((norm_parts_le y).2.2.trans hy) ((norm_parts_le (x - en v₀)).2.2.trans hxv)
    ((norm_parts_le (y - en w₀)).2.2.trans hyw) fun a => (hsep a).imp (fun h2 g hg => ?_) fun h2 g hg => ?_)
  · have h3 := h2 (en g) (en_mem_bl L.lev h' ht hg)
    rwa [← map_sub, (en (I := Om P) (E := L.E)).norm_map] at h3
  · have h3 := h2 (en g) (inner_en_bl L.lev h' ht hg)
    rwa [← map_sub, (en (I := Om P) (E := L.E)).norm_map] at h3

/-! ### The parts as separate assertions -/

section Defs

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] [Nonempty A] (lv : Lv (Om P)) (φ : A → P' →o P) (s : Bool) (ϱ δ ε : ℝ) (Sig : Set ℂ) (L₁ : Lv (Om P'))
  (V : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] L₁.E)

/-- Part (b). -/
def PB (C : ℝ) : Prop :=
  ∀ G : Bool × A → lv.E →L[ℂ] lv.E, (∀ i, G i ∈ lv.lev.WW 2) →
    ∃ q : ℂ[X], X ^ 2 ∣ q ∧ wt q ≤ C ∧ (∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) ∧ aeval L₁.S q ∈ L₁.lev.WW 2 ∧
      ‖aeval L₁.S q - cj V (bd G)‖ < δ

/-- Part (c). -/
def PC : Prop :=
  ∀ (x : lv.E) (L : P'), (∃ y ∈ bl L₁.lev (Sel false L),
      ‖V (cp fun i => selProj lv.lev s (φ i.2 L) x) - y‖ ≤ ϱ * ‖x‖) ∧
    ∃ y, (∀ g ∈ bl L₁.lev (Sel true L), inner ℂ y g = 0) ∧
      ‖V (cp fun i => x - selProj lv.lev s (φ i.2 L) x) - y‖ ≤ ϱ * ‖x‖

/-- Part (d), with the number `μ`. -/
def PD (μ : ℝ) : Prop :=
  ∀ (R : ℝ) (v w : lv.E) (x y : L₁.E), ‖x‖ ≤ 1 / ε → ‖y‖ ≤ 1 / ε →
    ‖x - V (cp fun _ => v)‖ ≤ R → ‖y - V (cp fun _ => w)‖ ≤ R →
    (∀ a : P', (∀ g ∈ bl L₁.lev (Sel false a), √2 * R + ε ≤ ‖V (cp fun _ => v) - g‖) ∨
      ∀ g, (∀ u ∈ bl L₁.lev (Sel true a), inner ℂ g u = 0) → √2 * R + ε ≤ ‖V (cp fun _ => w) - g‖) →
    ∃ G ∈ L₁.lev.WW 2, μ ≤ (inner ℂ y (G x)).re

/-- Part (e). -/
def PE : Prop :=
  ∀ D : L₁.E →L[ℂ] L₁.E, ‖D‖ ≤ 1 → D * L₁.S = L₁.S * D → (∀ G ∈ L₁.lev.WW 2, D * G = G * D) →
    ∃ (b₀ b₁ : ℂ) (g : Om P' → ℂ[X]), (∀ p, X ^ 2 ∣ g p) ∧ ‖comb L₁ b₀ b₁ g‖ ≤ 1 + ε ∧
      ∀ x, ‖D (V x) - comb L₁ b₀ b₁ g (V x)‖ ≤ ε * ‖x‖

end Defs

/-! ### The parts in the form of the statement -/

section Forms

variable {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
  [Fintype A] [Nonempty A] (lv : Lv (Om P)) (L : Lv (Om P')) (V : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] L.E)
  {t₁ t u : ℝ}
  (h' : IsLevel (Sn L.S L.v t₁ t) (fun i => mk (bw t i) 0 0) (L.d + 2)) (ht₁ : 0 ≤ t₁) (ht₁' : t₁ ≤ 1) (ht : 0 < t)
  (hT : ‖Tn L.v t‖ ≤ u) {κ : Type} [Fintype κ] {r : κ → L.E} {ν : κ → ℂ}

/-- The isometry of the copies into the new level. -/
noncomputable def nV : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] (nl L h').E := (en (I := Om P')).comp V

/-- The family in the new level. -/
noncomputable def nr (r : κ → L.E) : κ → (nl L h').E := fun k => en (I := Om P') (r k)

theorem form_o (h : Orthonormal ℂ r) : Orthonormal ℂ (nr L h' r) := by
  rw [orthonormal_iff_ite] at h ⊢
  intro i j
  exact ((en (I := Om P') (E := L.E)).inner_map_map (r i) (r j)).trans (h i j)

theorem form_r (h : ∀ k, iadj V (r k) = 0) (k : κ) : iadj (nV lv L V h') (nr L h' r k) = 0 :=
  (iadj_en_comp V (en (r k))).trans (h k)

include ht₁ hT in
theorem form_a {δ : ℝ} (hu : t₁ + u ≤ δ / 4) (h : ‖L.S - (cj V (bd fun _ => lv.S) + dgo r ν)‖ < δ / 2) :
    ‖(nl L h').S - (cj (nV lv L V h') (bd fun _ => lv.S) + dgo (nr L h' r) ν)‖ < δ := by
  refine lt_of_le_of_lt (add_a V ht₁ hT) ?_
  have h1 := lt_of_le_of_lt (norm_nonneg _) h
  linarith

include ht₁ ht₁' hT in
theorem form_b {Sig : Set ℂ} {C ε δ : ℝ} (hu : C * (2 * u) ≤ δ / 8) (h : ∀ G : Bool × A → lv.E →L[ℂ] lv.E,
    (∀ i, G i ∈ lv.lev.WW 2) → ∃ q : ℂ[X], X ^ 2 ∣ q ∧ wt q ≤ C ∧ (∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) ∧
      aeval L.S q ∈ L.lev.WW 2 ∧ ‖aeval L.S q - cj V (bd G)‖ < δ / 2) :
    PB lv δ ε Sig (nl L h') (nV lv L V h') C := by
  intro G hG
  obtain ⟨q, q1, q2, q3, q4, q5⟩ := h G hG
  obtain ⟨q', b1, b2, b3, b4, b5⟩ := add_b L.lev h' ht₁ ht₁' hT q1 q2 q3 q4.1
    ((norm_cj_le V (bd G)).trans (norm_bd_le zero_le_one fun i => (hG i).1)) q5 hu
  refine ⟨q', b1, b2, b3, b4, ?_⟩
  have h1 := cj_en_comp (I := Om P') V (bd G)
  rw [← h1] at b5
  exact b5

include ht in
theorem form_c {φ : A → P' →o P} {s : Bool} {ϱ : ℝ} (h : ∀ (x : lv.E) (L' : P'), (∃ y ∈ bl L.lev (Sel false L'),
      ‖V (cp fun i => selProj lv.lev s (φ i.2 L') x) - y‖ ≤ ϱ * ‖x‖) ∧
    ∃ y, (∀ g ∈ bl L.lev (Sel true L'), inner ℂ y g = 0) ∧
      ‖V (cp fun i => x - selProj lv.lev s (φ i.2 L') x) - y‖ ≤ ϱ * ‖x‖) :
    PC lv φ s ϱ (nl L h') (nV lv L V h') := fun x L' =>
  add_c L.lev h' ht (h x L')

include ht₁ ht₁' ht hT in
theorem form_d {K : ℝ} (hK : ∀ G ∈ L.lev.WW 2, ∃ g : Om P' → ℂ[X], (∀ p, X ^ 2 ∣ g p) ∧
      (∑ p, wt (g p) * ‖L.lev.pr p‖ ≤ K) ∧ G = ∑ p, aeval L.S (g p) * L.lev.pr p) {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    (hu1 : K * (2 * u) ≤ 1) (hu2 : K * (2 * u) ≤ μ * ε ^ 2 / 2)
    (h : ∀ (R : ℝ) (v w : lv.E) (x y : L.E), ‖x‖ ≤ 1 / ε → ‖y‖ ≤ 1 / ε →
      ‖x - V (cp fun _ => v)‖ ≤ R → ‖y - V (cp fun _ => w)‖ ≤ R →
      (∀ a : P', (∀ g ∈ bl L.lev (Sel false a), √2 * R + ε ≤ ‖V (cp fun _ => v) - g‖) ∨
        ∀ g, (∀ u ∈ bl L.lev (Sel true a), inner ℂ g u = 0) → √2 * R + ε ≤ ‖V (cp fun _ => w) - g‖) →
      ∃ G ∈ L.lev.WW 2, μ ≤ (inner ℂ y (G x)).re) : PD lv ε (nl L h') (nV lv L V h') (μ / 4) :=
  fun R v w _ _ hx hy hxv hyw hsep =>
    part_d_n L h' ht₁ ht₁' ht hT hK hε hμ hu1 hu2 (h R v w) hx hy hxv hyw hsep

theorem form_e {ε : ℝ}
    (he : ∀ D : NSp (Om P') L.E →L[ℂ] NSp (Om P') L.E, ‖D‖ ≤ 1 → D * Sn L.S L.v t₁ t = Sn L.S L.v t₁ t * D →
      (∀ G ∈ h'.WW 2, D * G = G * D) → ∃ (b₀ b₁ : ℂ) (g : Om P' → ℂ[X]), (∀ q, X ^ 2 ∣ g q) ∧
        ‖dd L.S t₁ t h' b₀ b₁ g‖ ≤ 1 + ε ∧ ∀ x, ‖D (en x) - dd L.S t₁ t h' b₀ b₁ g (en x)‖ ≤ ε * ‖x‖) :
    PE lv ε (nl L h') (nV lv L V h') := fun D hD hDS hDJ =>
  part_e L h' V he D hD hDS hDJ

end Forms

/-- The assertion of `stmt_next2` for given data. -/
def IsStep {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P'] [Fintype P']
    [Fintype A] [Nonempty A] (lv : Lv (Om P)) (φ : A → P' →o P) (s : Bool) (ϱ δ ε : ℝ) (Sig : Set ℂ) (Xi : Finset ℂ)
    (L₁ : Lv (Om P')) (V : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] L₁.E) (κ : Type) [Fintype κ] (r : κ → L₁.E)
    (ν : κ → ℂ) : Prop :=
      lv.d < L₁.d ∧ Orthonormal ℂ r ∧ (∀ k, iadj V (r k) = 0) ∧ (∀ k, ν k ∈ Sig) ∧
      (∀ ξ ∈ Xi, ∃ k, ν k = ξ) ∧
      ‖L₁.S - (cj V (bd fun _ => lv.S) + dgo r ν)‖ < δ ∧ (∃ C : ℝ, 0 < C ∧ PB lv δ ε Sig L₁ V C) ∧ PC lv φ s ϱ L₁ V ∧
        (Xi = ∅ → ∃ μ : ℝ, 0 < μ ∧ PD lv ε L₁ V μ) ∧ PE lv ε L₁ V

/-- The assertions for `W ⊕ W ⊕ L`, if the numbers are small. -/
theorem isStep_nl {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P']
    [Fintype P'] [Fintype A] [Nonempty A] [Nontrivial P'] (lv : Lv (Om P)) (φ : A → P' →o P) (s : Bool) {ϱ δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) {Sig : Set ℂ} {Xi : Finset ℂ} (L : Lv (Om P'))
    (V : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] L.E) {κ : Type} [Fintype κ] {r : κ → L.E} {ν : κ → ℂ}
    (a0 : lv.d < L.d) (a1 : Orthonormal ℂ r) (a2 : ∀ k, iadj V (r k) = 0) (a3 : ∀ k, ν k ∈ Sig)
    (a4 : ∀ ξ ∈ Xi, ∃ k, ν k = ξ) (a5 : ‖L.S - (cj V (bd fun _ => lv.S) + dgo r ν)‖ < δ / 2) {C : ℝ} (hC : 0 < C)
    (a6 : ∀ G : Bool × A → lv.E →L[ℂ] lv.E, (∀ i, G i ∈ lv.lev.WW 2) → ∃ q : ℂ[X], X ^ 2 ∣ q ∧ wt q ≤ C ∧
      (∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) ∧ aeval L.S q ∈ L.lev.WW 2 ∧ ‖aeval L.S q - cj V (bd G)‖ < δ / 2)
    (a7 : ∀ (x : lv.E) (L' : P'), (∃ y ∈ bl L.lev (Sel false L'),
        ‖V (cp fun i => selProj lv.lev s (φ i.2 L') x) - y‖ ≤ ϱ * ‖x‖) ∧
      ∃ y, (∀ g ∈ bl L.lev (Sel true L'), inner ℂ y g = 0) ∧
        ‖V (cp fun i => x - selProj lv.lev s (φ i.2 L') x) - y‖ ≤ ϱ * ‖x‖) {μ : ℝ} (hμ : 0 < μ)
    (a8 : Xi = ∅ → ∀ (R : ℝ) (v w : lv.E) (x y : L.E), ‖x‖ ≤ 1 / ε → ‖y‖ ≤ 1 / ε →
      ‖x - V (cp fun _ => v)‖ ≤ R → ‖y - V (cp fun _ => w)‖ ≤ R →
      (∀ a : P', (∀ g ∈ bl L.lev (Sel false a), √2 * R + ε ≤ ‖V (cp fun _ => v) - g‖) ∨
        ∀ g, (∀ u ∈ bl L.lev (Sel true a), inner ℂ g u = 0) → √2 * R + ε ≤ ‖V (cp fun _ => w) - g‖) →
      ∃ G ∈ L.lev.WW 2, μ ≤ (inner ℂ y (G x)).re)
    {K t₁ t u : ℝ} (h' : IsLevel (Sn L.S L.v t₁ t) (fun i => mk (bw t i) 0 0) (L.d + 2)) (ht₁ : 0 < t₁) (c1 : t₁ ≤ 1)
    (ht0 : 0 < t) (hT : ‖Tn L.v t‖ ≤ u) (hK' : ∀ G ∈ L.lev.WW 2, ∃ g : Om P' → ℂ[X], (∀ p, X ^ 2 ∣ g p) ∧
      (∑ p, wt (g p) * ‖L.lev.pr p‖ ≤ K) ∧ G = ∑ p, aeval L.S (g p) * L.lev.pr p) (n1 : t₁ + u ≤ δ / 4)
    (n2 : C * (2 * u) ≤ δ / 8) (n3 : K * (2 * u) ≤ 1) (n4 : K * (2 * u) ≤ μ * ε ^ 2 / 2)
    (he : ∀ D : NSp (Om P') L.E →L[ℂ] NSp (Om P') L.E, ‖D‖ ≤ 1 → D * Sn L.S L.v t₁ t = Sn L.S L.v t₁ t * D →
      (∀ G ∈ h'.WW 2, D * G = G * D) → ∃ (b₀ b₁ : ℂ) (g : Om P' → ℂ[X]), (∀ q, X ^ 2 ∣ g q) ∧
        ‖dd L.S t₁ t h' b₀ b₁ g‖ ≤ 1 + ε ∧ ∀ x, ‖D (en x) - dd L.S t₁ t h' b₀ b₁ g (en x)‖ ≤ ε * ‖x‖) :
    IsStep lv φ s ϱ δ ε Sig Xi (nl L h') (nV lv L V h') κ (nr L h' r) ν := by
  have hd := form_d lv L V h' ht₁.le c1 ht0 hT hK' hε hμ n3 n4
  exact ⟨Nat.lt_add_right 2 a0, form_o L h' a1, form_r lv L V h' a2, a3, a4, form_a lv L V h' ht₁.le hT n1 a5,
    ⟨C, hC, form_b lv L V h' ht₁.le c1 hT n2 a6⟩, form_c lv L V h' ht0 a7,
    fun hX => ⟨μ / 4, by positivity, hd (a8 hX)⟩, form_e lv L V h' he⟩

/-- **The additional summand**: from (a) to (d) for a level `L` to (a) to (e) for `W ⊕ W ⊕ L`. -/
theorem exists_isStep {P P' A : Type} [Lattice P] [BoundedOrder P] [Fintype P] [Lattice P'] [BoundedOrder P']
    [Fintype P'] [Fintype A] [Nonempty A] [Nontrivial P'] (lv : Lv (Om P)) (φ : A → P' →o P) (s : Bool) {ϱ δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) {Sig : Set ℂ} {Xi : Finset ℂ} (L : Lv (Om P'))
    (V : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] L.E) {κ : Type} [Fintype κ] {r : κ → L.E} {ν : κ → ℂ}
    (a0 : lv.d < L.d) (a1 : Orthonormal ℂ r) (a2 : ∀ k, iadj V (r k) = 0) (a3 : ∀ k, ν k ∈ Sig)
    (a4 : ∀ ξ ∈ Xi, ∃ k, ν k = ξ) (a5 : ‖L.S - (cj V (bd fun _ => lv.S) + dgo r ν)‖ < δ / 2) {C : ℝ} (hC : 0 < C)
    (a6 : ∀ G : Bool × A → lv.E →L[ℂ] lv.E, (∀ i, G i ∈ lv.lev.WW 2) → ∃ q : ℂ[X], X ^ 2 ∣ q ∧ wt q ≤ C ∧
      (∀ z ∈ Sig, ‖q.eval z‖ ≤ ε) ∧ aeval L.S q ∈ L.lev.WW 2 ∧ ‖aeval L.S q - cj V (bd G)‖ < δ / 2)
    (a7 : ∀ (x : lv.E) (L' : P'), (∃ y ∈ bl L.lev (Sel false L'),
        ‖V (cp fun i => selProj lv.lev s (φ i.2 L') x) - y‖ ≤ ϱ * ‖x‖) ∧
      ∃ y, (∀ g ∈ bl L.lev (Sel true L'), inner ℂ y g = 0) ∧
        ‖V (cp fun i => x - selProj lv.lev s (φ i.2 L') x) - y‖ ≤ ϱ * ‖x‖) {μ : ℝ} (hμ : 0 < μ)
    (a8 : Xi = ∅ → ∀ (R : ℝ) (v w : lv.E) (x y : L.E), ‖x‖ ≤ 1 / ε → ‖y‖ ≤ 1 / ε →
      ‖x - V (cp fun _ => v)‖ ≤ R → ‖y - V (cp fun _ => w)‖ ≤ R →
      (∀ a : P', (∀ g ∈ bl L.lev (Sel false a), √2 * R + ε ≤ ‖V (cp fun _ => v) - g‖) ∨
        ∀ g, (∀ u ∈ bl L.lev (Sel true a), inner ℂ g u = 0) → √2 * R + ε ≤ ‖V (cp fun _ => w) - g‖) →
      ∃ G ∈ L.lev.WW 2, μ ≤ (inner ℂ y (G x)).re) :
    ∃ (L' : Lv (Om P')) (V' : (PiLp 2 fun _ : Bool × A => lv.E) →ₗᵢ[ℂ] L'.E) (r' : κ → L'.E),
      IsStep lv φ s ϱ δ ε Sig Xi L' V' κ r' ν := by
  obtain ⟨K, hK, hK'⟩ := exists_K L.lev
  have _ : Nonempty (Om P') := ⟨⟨(⊤, ⊥), fun h => bot_ne_top (le_antisymm bot_le h)⟩⟩
  obtain ⟨Kₑ, hKₑ, hKₑ'⟩ := comm_e L.lev (lt_of_le_of_lt lv.lev.pos a0)
  obtain ⟨t₁, t, u, ht₁, c1, ht0, hT, hn, n1, n2, n3, n4, n5⟩ := exists_numbers (S := L.S) L.v L.lev.norm hδ hC.le hK
    hKₑ (show 0 < μ * ε ^ 2 / 2 by positivity) hε
  have h' := Sn_level L.lev ht₁.ne' ht0 hn
  exact ⟨nl L h', nV lv L V h', nr L h' r, isStep_nl lv φ s hδ hε L V a0 a1 a2 a3 a4 a5 hC a6 a7 hμ a8 h' ht₁ c1 ht0 hT
    hK' n1 n2 n3 n4 (hKₑ' h' ht₁ c1 ht0 hT n5)⟩

/-- **One step**, Proposition 4.6 (a) to (e). -/
theorem next2 : stmt_next2 := by
  intro P P' A _ _ _ _ _ _ _ _ _ lv φ hb ht s ϱ δ ε hϱ hδ hε hε1 Sig hJ hSc h0S hS8 Xi hXi
  obtain ⟨L, V, κ, i, r, ν, a0, a1, a2, a3, a4, a5, ⟨C, hC, a6⟩, a7, a8⟩ :=
    next lv φ hb ht s hϱ (half_pos hδ) hε hε1 hJ hSc h0S hS8 Xi hXi
  by_cases hX : Xi = ∅
  · obtain ⟨μ, hμ, a9⟩ := a8 hX
    obtain ⟨L', V', r', h⟩ := exists_isStep lv φ s hδ hε L V a0 a1 a2 a3 a4 a5 hC a6 a7 hμ fun _ => a9
    exact ⟨L', V', κ, i, r', ν, h⟩
  · obtain ⟨L', V', r', h⟩ := exists_isStep lv φ s hδ hε L V a0 a1 a2 a3 a4 a5 hC a6 a7 one_pos fun h => absurd h hX
    exact ⟨L', V', κ, i, r', ν, h⟩

/-- The statement contains `stmt_next`. -/
theorem next_of_next2 (h : stmt_next2) : stmt_next := by
  intro P P' A _ _ _ _ _ _ _ _ _ lv φ hb ht s ϱ δ ε hϱ hδ hε hε1 Sig hJ hSc h0S hS8 Xi hXi
  obtain ⟨L, V, κ, i, r, ν, a0, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ :=
    h lv φ hb ht s hϱ hδ hε hε1 hJ hSc h0S hS8 Xi hXi
  exact ⟨L, V, κ, i, r, ν, a0, a1, a2, a3, a4, a5, a6, a7, a8⟩

end FinInv.CompLat
