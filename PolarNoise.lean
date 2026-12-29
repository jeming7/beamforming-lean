import PolarInterval
import Bridge

/-! Identification of the physical scaled stochastic infimum for every team size. -/

open MeasureTheory ProbabilityTheory Beamforming.Asymptotic
noncomputable section
namespace Beamforming.Polar

variable {Ω : Type*} [MeasurableSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]

/-- The objective of the spacing interval is the scaled expected error of
the original drives, optimized jointly over the drives and separated arrays. -/
theorem expected_scaled_error {n N : ℕ} {k δ m₂ : ℝ} {γ : ℂ}
    {d : Direction (Space (n+1)) → ℂ} (hd : MemLp d 2 (directions (n+1)))
    (hdm : Measurable d) (hγ : γ ≠ 0) (hvar : ‖γ‖^2 < m₂)
    (ζ : (Fin N → Space (n+1)) → Direction (Space (n+1)) → Fin N → Ω → ℂ)
    (hζm : ∀ X, spaced δ X → ∀ i,
      Measurable (fun p : Direction (Space (n+1)) × Ω => ζ X p.1 i p.2))
    (hmean : ∀ X, spaced δ X → ∀ u i, (∫ ω, ζ X u i ω ∂ρ) = γ)
    (hm₂ : ∀ X, spaced δ X → ∀ u i, (∫ ω, ‖ζ X u i ω‖^2 ∂ρ) = m₂)
    (hind : ∀ X, spaced δ X → ∀ u, iIndepFun (ζ X u) ρ) :
    let χ := ‖γ‖^2 / (m₂ - ‖γ‖^2)
    scale k δ χ (n+1 : ℕ) N * sInf {r : ℝ | ∃ X, spaced δ X ∧ ∃ w : Fin N → ℂ,
      (∫ ω, ∫ u, ‖(∑ i, w i * ζ X u i ω * planeWave k (X i) u) - d u‖^2
        ∂directions (n+1) ∂ρ) = r} = scaledError (hd.toLp d) k δ χ N := by
  have hζ (X : Fin N → Space (n+1)) (hX : spaced δ X) (u : Direction (Space (n+1)))
      (i : Fin N) : MemLp (ζ X u i) 2 ρ := by
    have hm : Measurable (ζ X u i) :=
      (hζm X hX i).comp (measurable_const.prodMk measurable_id)
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    by_contra he
    exact (lt_of_le_of_lt (sq_nonneg ‖γ‖) hvar).ne ((integral_undef he).symm.trans (hm₂ X hX u i))
  have hg (X : Fin N → Space (n+1)) (i : Fin N) (u : Direction (Space (n+1))) :
      ‖planeWave k (X i) u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hm (X : Fin N → Space (n+1)) (i : Fin N) : Measurable (planeWave k (X i)) := by
    apply Continuous.measurable
    unfold planeWave
    fun_prop
  exact congrArg (scale k δ (‖γ‖^2 / (m₂ - ‖γ‖^2)) (n+1 : ℕ) N * ·)
    (BeamNoise.expected_optimum (spaced δ) (fun X i => planeWave k (X i)) d hγ hvar hd hdm
      hg hm hζm hζ hmean hm₂ hind)

#print axioms expected_scaled_error
end Beamforming.Polar
end
