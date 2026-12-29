import TestPowerPolar
import PolarCompact

/-! The physical spacing interval and lower bound using a pointwise
far-field estimate for polynomial test functions. -/
open MeasureTheory Filter Topology
open Beamforming.Profile Beamforming.Asymptotic Beamforming.Packing
noncomputable section
namespace Beamforming.Polar
variable {n : ℕ} {k δ χ : ℝ} {d : Fields (n+1)}

/-- The lower bound works for every nonzero square-integrable target.
There is no assumption of bounded scaled errors or of an upper construction. -/
theorem lower_from_far_field (hm : n+1 = 2 ∨ n+1 = 3) (hk : 0 < k) (hδ : 0 < δ)
    (hc : 0 < χ) (hd : d ≠ 0)
    (pack : PeriodicBound (n+1) δ (centerDensity (n+1) δ)) (hfar : PolynomialFar n k δ)
    {r : ℝ} (hr : r < lower (directions (n+1)) antipode d (n+1 : ℕ) (coefficientAt (n+1))) :
    ∀ᶠ N in atTop, r < scaledError d k δ χ N :=
  lower_of_polynomial hm hk hδ hc hd (polynomial_power_of_far hm hk hδ hc pack hfar) hr

/-- Bounds and one-sided limit. The three substantive inputs are visible.
In two dimensions the first is discharged by plane_pack. -/
theorem interval_from_far_field (hm : n+1 = 2 ∨ n+1 = 3) (hk : 0 < k) (hδ : 0 < δ)
    (hc : 0 < χ) (hd : d ≠ 0)
    (pack : PeriodicBound (n+1) δ (centerDensity (n+1) δ)) (hfar : PolynomialFar n k δ)
    (hdesign : ClippedConstructions d k δ χ) :
    let C := coefficientAt (n+1)
    let L := scaledError d k δ χ
    let m : ℝ := (n+1 : ℕ)
    let μ := directions (n+1)
    lower μ antipode d m C ≤ liminf L atTop ∧
    liminf L atTop ≤ limsup L atTop ∧
    limsup L atTop ≤ upper μ antipode d m C ∧
    upper μ antipode d m C ≤ 2 * lower μ antipode d m C ∧
    ((∀ᵐ u ∂μ, d u * d (antipode u) = 0) → Tendsto L atTop (𝓝 (exactCoefficient d))) :=
  interval_of_polynomial hm hk hδ hc hd (polynomial_power_of_far hm hk hδ hc pack hfar) hdesign

#print axioms lower_from_far_field
#print axioms interval_from_far_field
end Beamforming.Polar
end
