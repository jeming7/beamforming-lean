import Field
import Gauge

/-! Theorem 3 of the manuscript, for the coherent objective. Taking V to be
the complex L² space of directions gives both continuous and discrete arrays.
We allow a general position group with a right-invariant measure. -/
open MeasureTheory
open scoped InnerProductSpace
namespace Beamforming

variable {E V : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def feasible {n : ℕ} (D : Set E) (δ : ℝ) (X : Fin n → E) : Prop :=
  (∀ i, X i ∈ D) ∧ ∀ i j, i ≠ j → δ ≤ ‖X i - X j‖

/-- The lower bound holds simultaneously over the entire admissible set.
The upper bound uses any single admissible layout and any weights. -/
theorem finite_array_interval {n : ℕ} {δ χ t : ℝ} (D : Set E)
    (μ : Measure E) [Measure.IsAddRightInvariant μ] (g : E → V)
    (d z : V) (hz : z ≠ 0) (hc : 0 < χ)
    (K Φ : E → ℝ) (hK : Integrable K μ) (hK0 : ∀ y, 0 ≤ K y)
    (hKe : ∀ y, K (-y) = K y) (hB : 0 < ∫ y, K y ∂μ)
    (hpack : ∀ X : Fin n → E, feasible D δ X → ∀ᵐ y ∂μ, ∑ i, K (y - X i) ≤ 1)
    (hΦ : Integrable Φ μ) (hΦ0 : ∀ y, 0 ≤ Φ y)
    (hmajor : ∀ x ∈ D, power z (g x) ≤ t + (∫ y, K (x - y) * Φ y ∂μ) / (∫ y, K y ∂μ))
    (X : Fin n → E) (hX : feasible D δ X) (a : Fin n → ℂ) :
    ‖⟪z,d⟫_ℂ‖ ^ 2 / (‖z‖^2 + χ * ((n : ℝ)*t + (∫ y, Φ y ∂μ) / (∫ y, K y ∂μ))) ≤
      optimum χ d (feasible D δ) (fun Y : Fin n → E => g ∘ Y) ∧
    optimum χ d (feasible D δ) (fun Y : Fin n → E => g ∘ Y) ≤
      ‖(∑ i, a i • g (X i)) - d‖^2 + (∑ i, ‖a i‖^2) / χ := by
  refine interval hc d z hz (feasible D δ) (fun Y : Fin n → E => g ∘ Y) ?_ X hX a
  intro Y hY
  exact Gauge.total_power_even (P := fun x => power z (g x))
    hB hK hK0 hKe hΦ hΦ0 (hpack Y hY) (fun i => hmajor (Y i) (hY.1 i))

/-- The clipping clause, including both interval endpoints. The singleton
packing inequality and the existence of the local averages are explicit.
Only the error at positions in D is controlled. -/
theorem clipped_interval {n : ℕ} {δ χ τ ε r : ℝ} (D Ω : Set E)
    (μ : Measure E) [Measure.IsAddRightInvariant μ] (g : E → V)
    (d z : V) (hz : z ≠ 0) (hc : 0 < χ)
    (K U : E → ℝ) (hK : Integrable K μ) (hK0 : ∀ y, 0 ≤ K y)
    (hKe : ∀ y, K (-y) = K y) (hB : 0 < ∫ y, K y ∂μ)
    (hK1 : ∀ᵐ y ∂μ, K y ≤ 1)
    (hpack : ∀ X : Fin n → E, feasible D δ X → ∀ᵐ y ∂μ, ∑ i, K (y - X i) ≤ 1)
    (hsupp : ∀ y, r < ‖y‖ → K y = 0)
    (hΦ : Integrable (Gauge.clipped Ω U τ) μ)
    (hΩ : ∀ x ∈ D, τ + ε < power z (g x) → ∀ y, ‖y - x‖ ≤ r → y ∈ Ω)
    (havg : ∀ x ∈ D, Integrable (fun y => K (x - y) * U y) μ)
    (happrox : ∀ x ∈ D, |power z (g x) -
        (∫ y, K (x - y) * U y ∂μ) / (∫ y, K y ∂μ)| ≤ ε)
    (X : Fin n → E) (hX : feasible D δ X) (a : Fin n → ℂ) :
    ‖⟪z,d⟫_ℂ‖ ^ 2 / (‖z‖^2 + χ * ((n : ℝ)*(τ+ε) +
      (∫ y, Gauge.clipped Ω U τ y ∂μ) / (∫ y, K y ∂μ))) ≤
      optimum χ d (feasible D δ) (fun Y : Fin n → E => g ∘ Y) ∧
    optimum χ d (feasible D δ) (fun Y : Fin n → E => g ∘ Y) ≤
      ‖(∑ i, a i • g (X i)) - d‖^2 + (∑ i, ‖a i‖^2) / χ := by
  exact finite_array_interval D μ g d z hz hc K _ hK hK0 hKe hB hpack hΦ
    (Gauge.clipped_nonneg Ω U τ)
    (Gauge.major_of_clip (P := fun x => power z (g x)) hB rfl hK hK0 hK1 hKe
      hsupp hΦ hΩ havg happrox) X hX a

end Beamforming
