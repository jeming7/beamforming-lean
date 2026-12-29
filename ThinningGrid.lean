import ThinningRate
import CircleExpansion

/-! # Planar rate for the physical angular responses on the finite Fourier grid -/

open Finset MeasureTheory
namespace Beamforming.Thinning
open Angular Circle Height

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem planar_unit (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : ℝ) (p : ℝ × ℝ) :
    ‖planarL2 μ q p‖ = 1 := by
  have h : ‖planarL2 μ q p‖ ^ 2 = 1 := by
    rw [BeamNoise.norm_sq_L2]
    have he : (fun u => ‖planarL2 μ q p u‖ ^ 2) =ᵐ[μ] fun _ => (1 : ℝ) := by
      filter_upwards [(planar_mem μ q p).coeFn_toLp] with u hu
      rw [planarL2, hu, planar, phase_unit, one_pow]
    rw [integral_congr_ae he]
    simp
  nlinarith [norm_nonneg (planarL2 μ q p)]

theorem grid_rate {D : ℕ} {δ χ A B : ℝ}
    (hδ : 0 < δ) (hχ : 0 < χ) (q : ℝ) (d : Lp ℂ 2 μ)
    (a : ∀ M, Grid M → ℂ)
    (hdeg : ∀ M, 1 ≤ M → ∀ i : Grid M, (univ.filter (fun j => i ≠ j ∧
      ((site q i).1 - (site q j).1)^2 + ((site q i).2 - (site q j).2)^2 < δ^2)).card ≤ D)
    (hres : ∀ M, 1 ≤ M →
      ‖(∑ i, a M i • planarL2 μ q (site q i)) - d‖^2 ≤ A / (M:ℝ))
    (hen : ∀ M, 1 ≤ M → ∑ i, ‖a M i‖^2 ≤ B / (M:ℝ)) :
    ∃ U : ℝ, 0 < U ∧ ∀ n ≥ 1,
      ∃ (Q : Fin n → ℝ × ℝ) (b : Fin n → ℂ),
        (∀ i j, i ≠ j → δ^2 ≤ sqDist Q i j) ∧
        error χ d (planarL2 μ q ∘ Q) b ≤ U / Real.sqrt n := by
  refine planar_rate hδ hχ d (planarL2 μ q) (planar_unit μ q) Grid
    (fun _ => site q) a ?_ hdeg hres hen
  intro M hM
  simp only [Grid, Ix, Fintype.card_prod, Fintype.card_fin, sq]
  exact Nat.mul_le_mul (by omega) (by omega)

end Beamforming.Thinning
