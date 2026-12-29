import Profile
import Mathlib.Tactic.Ring

/-! Passing from disjoint windows to the radial coefficient, after
the asymptotic calculation for fixed windows. All ratios of integrals
are treated explicitly and the dominating function need only be integrable. -/
open MeasureTheory Filter Topology
namespace Beamforming.Layers
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ}

/-- A partition of the target reconstructs the field at the line multipliers. -/
theorem line_sum (ψ c : Fin m → ℝ) (d : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hc : ∀ j, 0 < c j) (hψ : ∑ j, ψ j = 1) :
    (∑ j, (2*(c j : ℂ)*ρ) * (ψ j * d / (2*(c j : ℂ)*ρ))) = d := by
  have he (j : Fin m) : (2*(c j : ℂ)*ρ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (hc j).ne'))
      (Complex.ofReal_ne_zero.mpr hρ.ne')
  simp_rw [mul_div_cancel₀ _ (he _)]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hψ, Complex.ofReal_one, one_mul]

theorem mask_integral {p : Ω → ℝ} (hp : Integrable p μ)
    {q : ℝ} (ψ : ℕ → Ω → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (ψ n) μ)
    (hψ : ∀ n u, 0 ≤ ψ n u ∧ ψ n u ≤ 1)
    (hlim : ∀ᵐ u ∂μ, Tendsto (fun n => ψ n u) atTop (𝓝 q)) :
    Tendsto (fun n => ∫ u, p u * (ψ n u)^2 ∂μ) atTop
      (𝓝 ((∫ u, p u ∂μ) * q^2)) := by
  rw [← integral_mul_const]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖p u‖)
    (Eventually.of_forall fun n => hp.1.mul ((hm n).pow 2)) ?_ hp.norm ?_
  · refine Eventually.of_forall fun n => ae_of_all μ fun u => ?_
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      nlinarith [(hψ n u).1,(hψ n u).2])
  · filter_upwards [hlim] with u hu
    exact tendsto_const_nhds.mul (hu.pow 2)

/-- The integral in (20) tends to the unmasked integral. Each of the m
summands contributes exactly one m-th. Here p is b²/ρ. -/
theorem layer_limit (hm : 0 < m) {p : Ω → ℝ} (hp : Integrable p μ)
    (ψ : Fin m → ℕ → Ω → ℝ) (c e : Fin m → ℕ → ℝ)
    (hmeas : ∀ j n, AEStronglyMeasurable (ψ j n) μ)
    (hψ : ∀ j n u, 0 ≤ ψ j n u ∧ ψ j n u ≤ 1)
    (hlim : ∀ j, ∀ᵐ u ∂μ, Tendsto (fun n => ψ j n u) atTop (𝓝 (1/(m:ℝ))))
    (hc : ∀ j, Tendsto (c j) atTop (𝓝 (1/(m:ℝ))))
    (he : ∀ j, Tendsto (e j) atTop (𝓝 (1/(m:ℝ)))) :
    Tendsto (fun n => ∫ u, p u * ∑ j, e j n * (ψ j n u)^2 / (c j n)^2 ∂μ)
      atTop (𝓝 (∫ u, p u ∂μ)) := by
  have hpos : 0 < (m:ℝ) := by positivity
  have hi (n : ℕ) (j : Fin m) : Integrable (fun u => p u * (ψ j n u)^2) μ := by
    refine hp.norm.mono' (hp.1.mul ((hmeas j n).pow 2)) ?_
    refine ae_of_all μ fun u => ?_
    change ‖p u * (ψ j n u)^2‖ ≤ ‖p u‖
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (by
      nlinarith [(hψ j n u).1,(hψ j n u).2])
  have hsum (n : ℕ) :
      (∫ u, p u * ∑ j, e j n * (ψ j n u)^2 / (c j n)^2 ∂μ) =
      ∑ j, (e j n / (c j n)^2) * (∫ u, p u * (ψ j n u)^2 ∂μ) := by
    have hx (u : Ω) : p u * ∑ j, e j n * (ψ j n u)^2 / (c j n)^2 =
        ∑ j, (e j n / (c j n)^2) * (p u * (ψ j n u)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hx]
    rw [integral_finset_sum Finset.univ
      (f := fun j u => (e j n / (c j n)^2) * (p u * (ψ j n u)^2))
      (fun j _ => (hi n j).const_mul _)]
    simp_rw [integral_const_mul]
  simp_rw [hsum]
  have hterm (j : Fin m) :
      Tendsto (fun n => (e j n / (c j n)^2) * (∫ u, p u * (ψ j n u)^2 ∂μ)) atTop
        (𝓝 ((∫ u, p u ∂μ) / m)) := by
    have ht := ((he j).div ((hc j).pow 2) (by positivity)).mul
      (mask_integral hp (ψ j) (hmeas j) (hψ j) (hlim j))
    convert ht using 2
    field_simp
  have hh := tendsto_finset_sum Finset.univ (fun j _ => hterm j)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hpos.ne'] using hh
end
end Beamforming.Layers
