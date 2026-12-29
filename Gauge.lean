import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

open MeasureTheory

/-!
# Packing gauges and the power bound in Theorem 3

The proof sums the spatial averages without using a placement grid.
Right-invariant integration suffices for translating the gauge. The
underlying summation argument works for arbitrary measures.
-/

namespace Gauge

section ArbitraryMeasure

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

private theorem weighted_integrable {W Φ : E → ℝ}
    (hW : AEStronglyMeasurable W μ) (hW0 : ∀ y, 0 ≤ W y)
    (hW1 : ∀ᵐ y ∂μ, W y ≤ 1) (hΦ : Integrable Φ μ) (hΦ0 : ∀ y, 0 ≤ Φ y) :
    Integrable (fun y => W y * Φ y) μ := by
  refine hΦ.mono_nonneg (hW.mul hΦ.aestronglyMeasurable)
    (ae_of_all μ (fun y => mul_nonneg (hW0 y) (hΦ0 y))) ?_
  filter_upwards [hW1] with y hy
  exact mul_le_of_le_one_left (hΦ0 y) hy

/-- The integral of the sum of the weighted functions is at most the total
mass of the majorant. The packing condition itself supplies integrability of
each product, even if the majorant is unbounded. -/
theorem sum_of_averages {n : ℕ} {W : Fin n → E → ℝ} {Φ : E → ℝ}
    (hW : ∀ i, AEStronglyMeasurable (W i) μ)
    (hW0 : ∀ i y, 0 ≤ W i y)
    (hΦ : Integrable Φ μ) (hΦ0 : ∀ y, 0 ≤ Φ y)
    (hpack : ∀ᵐ y ∂μ, ∑ i, W i y ≤ 1) :
    (∑ i, ∫ y, W i y * Φ y ∂μ) ≤ ∫ y, Φ y ∂μ := by
  have hint (i : Fin n) : Integrable (fun y => W i y * Φ y) μ := by
    refine weighted_integrable (hW i) (hW0 i) ?_ hΦ hΦ0
    filter_upwards [hpack] with y hy
    exact (Finset.single_le_sum (f := fun j => W j y)
      (fun j _ => hW0 j y) (Finset.mem_univ i)).trans hy
  rw [← integral_finset_sum Finset.univ (f := fun i y => W i y * Φ y) (fun i _ => hint i)]
  refine integral_mono_ae (integrable_finset_sum Finset.univ (fun i _ => hint i)) hΦ ?_
  filter_upwards [hpack] with y hy
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (hΦ0 y) hy

end ArbitraryMeasure

section Translates

variable {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
  {μ : Measure E} [Measure.IsAddRightInvariant μ]

/-- Theorem 3, spatial estimate for the test power at the n agents. -/
theorem total_power {n : ℕ} {X : Fin n → E} {K Φ P : E → ℝ} {B t : ℝ}
    (hB : 0 < B) (hK : Integrable K μ) (hK0 : ∀ y, 0 ≤ K y)
    (hΦ : Integrable Φ μ) (hΦ0 : ∀ y, 0 ≤ Φ y)
    (hpack : ∀ᵐ y ∂μ, ∑ i, K (y - X i) ≤ 1)
    (hmajor : ∀ i, P (X i) ≤ t + (∫ y, K (y - X i) * Φ y ∂μ) / B) :
    ∑ i, P (X i) ≤ (n : ℝ) * t + (∫ y, Φ y ∂μ) / B := by
  have hsum := sum_of_averages (W := fun i y => K (y - X i))
    (fun i => (hK.comp_sub_right (X i)).aestronglyMeasurable)
    (fun i y => hK0 _) hΦ hΦ0 hpack
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmajor i)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact add_le_add_right (div_le_div_of_nonneg_right hsum hB.le) _

end Translates

section PositivePart

variable {E : Type*}

/-- Positive part restricted to the set Ω. -/
noncomputable def clipped (Ω : Set E) (U : E → ℝ) (τ : ℝ) : E → ℝ :=
  Ω.indicator (fun y => max (U y - τ) 0)

theorem clipped_nonneg (Ω : Set E) (U : E → ℝ) (τ : ℝ) (y : E) :
    0 ≤ clipped Ω U τ y := by
  exact Set.indicator_nonneg (fun z _ => le_max_right (U z - τ) 0) y

end PositivePart

section Even

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- An even gauge gives the usual convolution centred at x. -/
theorem integral_even {K : E → ℝ} (heven : ∀ z, K (-z) = K z)
    (μ : Measure E) (x : E) (V : E → ℝ) :
    (∫ y, K (x - y) * V y ∂μ) = ∫ y, K (y - x) * V y ∂μ := by
  have eq (y : E) : K (x - y) = K (y - x) := by
    simpa only [neg_sub] using heven (y - x)
  simp_rw [eq]

variable [MeasurableAdd E] {μ : Measure E} [Measure.IsAddRightInvariant μ]

/-- The spatial bound with convolution in the convention K(x-y). -/
theorem total_power_even {n : ℕ} {X : Fin n → E} {K Φ P : E → ℝ} {B t : ℝ}
    (hB : 0 < B) (hK : Integrable K μ) (hK0 : ∀ y, 0 ≤ K y)
    (heven : ∀ z, K (-z) = K z)
    (hΦ : Integrable Φ μ) (hΦ0 : ∀ y, 0 ≤ Φ y)
    (hpack : ∀ᵐ y ∂μ, ∑ i, K (y - X i) ≤ 1)
    (hmajor : ∀ i, P (X i) ≤ t + (∫ y, K (X i - y) * Φ y ∂μ) / B) :
    ∑ i, P (X i) ≤ (n : ℝ) * t + (∫ y, Φ y ∂μ) / B := by
  refine total_power hB hK hK0 hΦ hΦ0 hpack ?_
  intro i
  rw [← integral_even heven]
  exact hmajor i

/-- Clipping part of Theorem 3. The singleton packing inequality is K ≤ 1
almost everywhere. The integrability hypothesis for K * U means the local
average at an admissible position exists as a finite Lebesgue integral. -/
theorem major_of_clip {K U P : E → ℝ} {Ω D : Set E} {B τ ε r : ℝ}
    (hB : 0 < B) (hmass : (∫ y, K y ∂μ) = B)
    (hK : Integrable K μ) (hK0 : ∀ y, 0 ≤ K y)
    (hK1 : ∀ᵐ y ∂μ, K y ≤ 1) (heven : ∀ z, K (-z) = K z)
    (hsupp : ∀ z, r < ‖z‖ → K z = 0)
    (hΦ : Integrable (clipped Ω U τ) μ)
    (hΩ : ∀ x ∈ D, τ + ε < P x → ∀ y, ‖y - x‖ ≤ r → y ∈ Ω)
    (havg : ∀ x ∈ D, Integrable (fun y => K (x - y) * U y) μ)
    (happrox : ∀ x ∈ D, |P x - (∫ y, K (x - y) * U y ∂μ) / B| ≤ ε) :
    ∀ x ∈ D, P x ≤ τ + ε + (∫ y, K (x - y) * clipped Ω U τ y ∂μ) / B := by
  intro x hx
  rcases le_or_gt (P x) (τ + ε) with hlow | hhigh
  · exact hlow.trans (le_add_of_nonneg_right (div_nonneg
      (integral_nonneg (fun y => mul_nonneg (hK0 _) (clipped_nonneg _ _ _ y))) hB.le))
  have hshift (y : E) : K (x - y) = K (y - x) := by
    simpa only [neg_sub] using heven (y - x)
  have hKI : Integrable (fun y => K (x - y)) μ := by
    simp_rw [hshift]
    exact hK.comp_sub_right x
  have h1 : ∀ᵐ y ∂μ, K (x - y) ≤ 1 := by
    simp_rw [hshift]
    exact (measurePreserving_sub_right μ x).quasiMeasurePreserving.ae hK1
  have hI := weighted_integrable hKI.aestronglyMeasurable (fun y => hK0 (x - y)) h1
    hΦ (clipped_nonneg _ _ _)
  have hmass' : (∫ y, K (x - y) ∂μ) = B := by
    simp_rw [hshift]
    exact (integral_sub_right_eq_self K x).trans hmass
  have hint : (∫ y, K (x - y) * U y ∂μ) ≤
      ∫ y, K (x - y) * τ + K (x - y) * clipped Ω U τ y ∂μ := by
    refine integral_mono (havg x hx) ((hKI.mul_const τ).add hI) ?_
    intro y
    change K (x - y) * U y ≤ K (x - y) * τ + K (x - y) * clipped Ω U τ y
    rcases le_or_gt ‖y - x‖ r with hnear | hfar
    · rw [← mul_add, clipped, Set.indicator_of_mem (hΩ x hx hhigh y hnear)]
      exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (U y - τ) 0]) (hK0 _)
    · simp only [hshift, hsupp _ hfar, zero_mul, add_zero, le_refl]
  rw [integral_add (hKI.mul_const τ) hI, integral_mul_const, hmass'] at hint
  have hquot := div_le_div_of_nonneg_right hint hB.le
  rw [add_div, mul_div_cancel_left₀ τ hB.ne'] at hquot
  linarith only [hquot, (abs_sub_le_iff.mp (happrox x hx)).1]

end Even

end Gauge
