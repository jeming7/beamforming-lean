import PolarCompact
import TestPowerPolar
import SmoothWeighted

/-! The one-sided shape reduction with the same far-field estimate as the lower bound. -/
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open Beamforming.Profile Beamforming.Asymptotic Beamforming.Rigidity Beamforming.Packing
noncomputable section
namespace Beamforming.Polar

variable {n : ℕ} {k δ χ : ℝ} {d : Fields (n+1)}

theorem shape_from_far_field (hm : n+1 = 2 ∨ n+1 = 3) (hk : 0 < k) (hδ : 0 < δ)
    (hc : 0 < χ) (hd : d ≠ 0)
    (hos : ∀ᵐ u ∂directions (n+1), d u * d (antipode u) = 0)
    (pack : PeriodicBound (n+1) δ (centerDensity (n+1) δ))
    {X : (N : ℕ) → Fin (N+1) → Vec (n+1)} (sep : ∀ N, Spaced δ (X N))
    (hlim : Tendsto (layoutError X d (wave k ∘ euclidean (n+1)) k δ χ)
      atTop (𝓝 (exactCoefficient d)))
    (hfar : PolynomialFar n k δ)
    (φ : Vec (n+1) → ℝ) (hcφ : Continuous φ) {C : ℝ} (h : ∀ x, |φ x| ≤ C) :
    Tendsto (fun N => empirical (Packing.sequence (dilation (n+1)) X) N φ) atTop
      (𝓝 (∫ x, φ x * filled (cubeWeight δ d) (centerDensity (n+1) δ) (selectedLevel δ d) x)) := by
  refine shape_from_power hm hk hδ hc hd hos pack sep hlim ?_ φ hcφ h
  intro s f hs hv ha
  obtain ⟨p,hne,hp,hB⟩ := polynomial_weighted_approximation hm hδ hd ha
  have hr (N : ℕ) : 0 < dilation (n+1) N := by unfold dilation; positivity
  have ht' (N : ℕ) : dilation (n+1) N ^ (n+1) = ((N+1 : ℕ) : ℝ) :=
    Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero n)
  refine ⟨fun j => polyField (p j), fun j => ∫ x, polyWeight δ (p j) x * f x, hp,hB,?_⟩
  intro j
  exact ⟨hne j, collected_along_far hm hk hδ hc pack hfar sep hr ht' hs hv ha.1 (hne j)⟩

#print axioms shape_from_far_field
end Beamforming.Polar
end
