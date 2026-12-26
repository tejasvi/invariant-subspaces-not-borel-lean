import FinInv.SpecCompLat

/-!
# The strong operator topology and the Wijsman topology

`strongLat_eq : stmt_strongLat` (`FinInv/SpecCompLat.lean`). Since `dist(x, N) = ‖x - P_N x‖`, the strong topology is
finer than the Wijsman topology. For the converse let `N` converge to `N₀` in the Wijsman topology, `y = P_{N₀} x` and
`z = x - y`. Then `P_N x - y = (P_N y - y) + P_N z`, the norm of the first vector is `dist(y, N) → dist(y, N₀) = 0`,
and `‖P_N z‖² = ‖z‖² - dist(z, N)² → ‖z‖² - dist(z, N₀)² = 0`, because `z ⊥ N₀`.
-/

namespace FinInv.CompLat

open Filter Topology ISP FinInv.ContLat

universe u

section Proj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}

theorem dist_latProj (N : ↥(Lat T)) (x : H) : ‖x - latProj N x‖ = Metric.infDist x ((N : Submodule ℂ H) : Set H) := by
  have _ : CompleteSpace (N : Submodule ℂ H) := N.2.1.completeSpace_coe
  rw [← dist_eq_norm]
  exact Submodule.dist_starProjection_eq_infDist _ _

theorem norm_sq_latProj (N : ↥(Lat T)) (x : H) :
    ‖latProj N x‖ ^ 2 = ‖x‖ ^ 2 - Metric.infDist x ((N : Submodule ℂ H) : Set H) ^ 2 := by
  have _ : CompleteSpace (N : Submodule ℂ H) := N.2.1.completeSpace_coe
  have h1 : inner ℂ (x - latProj N x) (latProj N x) = 0 :=
    Submodule.starProjection_inner_eq_zero x _ (Submodule.starProjection_apply_mem _ x)
  have h2 := norm_add_sq (𝕜 := ℂ) (x - latProj N x) (latProj N x)
  rw [h1, sub_add_cancel, dist_latProj, map_zero] at h2
  linarith

theorem latProj_mem (N : ↥(Lat T)) (x : H) : latProj N x ∈ (N : Submodule ℂ H) := by
  have _ : CompleteSpace (N : Submodule ℂ H) := N.2.1.completeSpace_coe
  exact Submodule.starProjection_apply_mem _ x

theorem latProj_sub_self (N : ↥(Lat T)) (x : H) : latProj N (x - latProj N x) = 0 := by
  have _ : CompleteSpace (N : Submodule ℂ H) := N.2.1.completeSpace_coe
  have h1 : latProj N (latProj N x) = latProj N x :=
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ x)
  rw [map_sub, h1, sub_self]

end Proj

/-- The strong operator topology on `Lat T` is the Wijsman topology. -/
theorem strongLat_eq : stmt_strongLat.{u} := by
  intro H _ _ _ T
  refine le_antisymm ?_ ?_
  · let _ := strongLat T
    have h1 : Continuous fun (N : ↥(Lat T)) (x : H) => latProj N x := continuous_induced_dom
    refine continuous_iff_le_induced.1 (continuous_pi fun x => ?_)
    simp only [← dist_latProj]
    exact (continuous_const.sub ((continuous_apply x).comp h1)).norm
  · let _ := wijsman (Lat T)
    have h1 : Continuous fun (N : ↥(Lat T)) (x : H) => Metric.infDist x ((N : Submodule ℂ H) : Set H) :=
      continuous_induced_dom
    have h2 : ∀ x : H, Continuous fun N : ↥(Lat T) => Metric.infDist x ((N : Submodule ℂ H) : Set H) := fun x =>
      (continuous_apply x).comp h1
    refine continuous_iff_le_induced.1 (continuous_pi fun x => continuous_iff_continuousAt.2 fun N₀ => ?_)
    set y := latProj N₀ x with hy
    set z := x - y with hz
    have h3 : Tendsto (fun N : ↥(Lat T) => ‖latProj N y - y‖) (𝓝 N₀) (𝓝 0) := by
      have h4 := (h2 y).tendsto N₀
      rw [((N₀.2.1.mem_iff_infDist_zero ⟨0, Submodule.zero_mem _⟩).1 (latProj_mem N₀ x) :
        Metric.infDist y ((N₀ : Submodule ℂ H) : Set H) = 0)] at h4
      simpa only [← dist_latProj, norm_sub_rev y] using h4
    have h5 : Tendsto (fun N : ↥(Lat T) => ‖latProj N z‖ ^ 2) (𝓝 N₀) (𝓝 0) := by
      have h6 : Tendsto (fun N : ↥(Lat T) => ‖latProj N z‖ ^ 2) (𝓝 N₀) (𝓝 (‖latProj N₀ z‖ ^ 2)) := by
        simp only [norm_sq_latProj]
        exact tendsto_const_nhds.sub (((h2 z).tendsto N₀).pow 2)
      rwa [hz, hy, latProj_sub_self, norm_zero, zero_pow two_ne_zero] at h6
    have h7 : Tendsto (fun N : ↥(Lat T) => ‖latProj N z‖) (𝓝 N₀) (𝓝 0) := by
      have h8 := (Real.continuous_sqrt.tendsto 0).comp h5
      rw [Real.sqrt_zero] at h8
      exact h8.congr fun N => Real.sqrt_sq (norm_nonneg _)
    have h9 := h3.add h7
    rw [add_zero] at h9
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) h9)
    have h10 : latProj N x - latProj N₀ x = (latProj N y - y) + latProj N z := by
      rw [hz, map_sub]
      abel
    rw [h10]
    exact norm_add_le _ _

end FinInv.CompLat
