import CompactDensity
import PolarInterval
import KeplerBridgePlanar

/-! Subsequence extraction and geometric input for the physical limiting shape. -/
open MeasureTheory Filter Topology
open Beamforming.Profile Beamforming.Asymptotic Beamforming.Rigidity Beamforming.Packing

noncomputable section
namespace Beamforming.Polar

variable {n : ℕ} {k δ χ : ℝ} {d : Fields (n+1)}

theorem plane_pack (hδ : 0 < δ) : PeriodicBound 2 δ (centerDensity 2 δ) := by
  convert periodicBound_two hδ using 1
  unfold centerDensity density
  rw [physical_constants_two.2.2.2]
  rw [Real.rpow_neg hδ.le, Real.rpow_natCast]
  ring

theorem space_pack (hδ : 0 < δ)
    (kepler : ∀ V : Set (EuclideanSpace ℝ (Fin 3)),
      (∀ u ∈ V, ∀ v ∈ V, dist u v < 2 → u = v) →
      ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
        ((V ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r).ncard : ℝ) ≤
          Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2) :
    PeriodicBound 3 δ (centerDensity 3 δ) := by
  convert periodicBound_three hδ kepler using 1
  unfold centerDensity density
  rw [physical_constants_three.2.2.2]
  rw [Real.rpow_neg hδ.le, Real.rpow_natCast]
  ring

/-- It suffices to control the field on actual vague limits. This theorem
derives their existence, absolute continuity and packing cap. -/
theorem shape_from_power (hm : n+1 = 2 ∨ n+1 = 3) (hk : 0 < k) (hδ : 0 < δ)
    (hc : 0 < χ) (hd : d ≠ 0)
    (hos : ∀ᵐ u ∂directions (n+1), d u * d (antipode u) = 0)
    (pack : PeriodicBound (n+1) δ (centerDensity (n+1) δ))
    {X : (N : ℕ) → Fin (N+1) → Vec (n+1)} (sep : ∀ N, Spaced δ (X N))
    (hlim : Tendsto (layoutError X d (wave k ∘ euclidean (n+1)) k δ χ)
      atTop (𝓝 (exactCoefficient d)))
    (bounds : ∀ (s : ℕ → ℕ) (f : Vec (n+1) → ℝ), StrictMono s →
      VagueAlong volume (Packing.sequence (dilation (n+1)) X) s f →
      Admissible volume (centerDensity (n+1) δ) f →
      ApproxOn X d (wave k ∘ euclidean (n+1)) k δ χ s
        (pairingSq (n+1 : ℕ) d) (∫ x, cubeWeight δ d x * f x))
    (φ : Vec (n+1) → ℝ) (hcφ : Continuous φ) {C : ℝ} (h : ∀ x, |φ x| ≤ C) :
    Tendsto (fun N => empirical (Packing.sequence (dilation (n+1)) X) N φ) atTop
      (𝓝 (∫ x, φ x * filled (cubeWeight δ d) (centerDensity (n+1) δ) (selectedLevel δ d) x)) := by
  refine physical_shape hm hk hδ hc hd hos pack sep hlim ?_ φ hcφ h
  intro s hs
  have hr (N : ℕ) : 0 < dilation (n+1) N := by unfold dilation; positivity
  have ht (N : ℕ) : dilation (n+1) N ^ (n+1) = ((N+1 : ℕ) : ℝ) :=
    Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero n)
  have hν : 0 < centerDensity (n+1) δ := by
    have hβ := (constants_pos hm).2.2
    unfold centerDensity density
    positivity
  obtain ⟨t,f,hmono,hv,ha⟩ := subsequence_density pack hδ hν sep hr ht s hs
  exact ⟨t,f,hmono,hv,ha.1,bounds _ _ (hs.comp hmono) hv ha⟩

#print axioms plane_pack
#print axioms space_pack
#print axioms shape_from_power

end Beamforming.Polar
end
