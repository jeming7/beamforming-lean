import CircleEstimates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Uniform estimates on the row mass of the finite angular kernel. -/
open MeasureTheory Real Set
open scoped ENNReal
namespace Beamforming.Circle
noncomputable section
variable {M : ℕ}

def mass (M : ℕ) (u : ℝ) :=
  (2*π)⁻¹ * ∫ t in -π..π, K M u (u+t)

lemma K_cont (M : ℕ) : Continuous (Function.uncurry (K M)) := by
  unfold Function.uncurry K amp dir phase
  fun_prop

lemma K_int (M : ℕ) (u a b : ℝ) :
    IntervalIntegrable (fun t => K M u (u+t)) volume a b :=
  ((K_cont M).comp (show Continuous (fun t : ℝ => (u,u+t)) by fun_prop)).intervalIntegrable a b

lemma env_cont (M : ℕ) : Continuous (env M) := by
  unfold env
  exact continuous_const.div (by fun_prop) (fun t => by positivity)

lemma env_integral (M : ℕ) : (∫ t in -π..π, env M t) ≤ 2 := by
  have h : (∫ t in (0:ℝ)..π, env M t) ≤ 1 := by
    have e : ∀ x ∈ uIcc 0 π, HasDerivAt (fun t => -(1+(M:ℝ)*t)⁻¹) (env M x) x := by
      intro x hx
      rw [uIcc_of_le Real.pi_pos.le] at hx
      have h0 := hx.1
      have hn : 1+(M:ℝ)*x ≠ 0 := by positivity
      have h1 := ((((hasDerivAt_id' x).const_mul (M:ℝ)).const_add 1).inv hn).neg
      simpa [env,abs_of_nonneg h0,neg_div] using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt e ((env_cont M).intervalIntegrable _ _)]
    simp only [mul_zero,add_zero,inv_one]
    linarith [show (0:ℝ) ≤ (1+(M:ℝ)*π)⁻¹ by positivity]
  have he := intervalIntegral.integral_comp_neg (env M) (a := 0) (b := π)
  have hev : (fun t => env M (-t)) = env M := by ext t; simp [env]
  rw [hev,neg_zero] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((env_cont M).intervalIntegrable (-π) 0) ((env_cont M).intervalIntegrable 0 π), ← he]
  linarith

lemma mass_upper (hM : 0 < M) (u : ℝ) : mass M u ≤ 578 := by
  have hi := intervalIntegral.integral_mono_on (show -π ≤ π by linarith [pi_pos])
    (K_int M u _ _) ((env_cont M).intervalIntegrable _ _ |>.const_mul 289)
    (fun t ht => K_env hM u t (abs_le.mpr ht))
  rw [intervalIntegral.integral_const_mul] at hi
  rw [mass, inv_mul_le_iff₀ (by positivity : (0:ℝ)<2*π)]
  linarith [env_integral M,Real.pi_gt_three]

lemma mass_lower (hM : 0 < M) (u : ℝ) : 1/4096 ≤ mass M u := by
  let r := 1/(2*(M:ℝ))
  have hp : 0 < r := by unfold r; positivity
  have hr : r ≤ π := by
    have h1 : (1:ℝ) ≤ M := by exact_mod_cast hM
    unfold r
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hi := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ r from hp.le)
    (intervalIntegrable_const (c := (M:ℝ)/256)) (K_int M u _ _)
    (fun t ht => K_small hM u t (by rw [abs_of_nonneg ht.1];exact ht.2))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  have he : r * ((M:ℝ)/256) = 1/512 := by unfold r; field_simp; ring
  rw [he] at hi
  have hleft := intervalIntegral.integral_nonneg (μ := volume) (show -π ≤ (0:ℝ) by linarith [pi_pos])
    (fun t _ => K_nonneg M u (u+t))
  have hright := intervalIntegral.integral_nonneg (μ := volume) hr (fun t _ => K_nonneg M u (u+t))
  rw [mass, ← intervalIntegral.integral_add_adjacent_intervals (K_int M u (-π) 0)
    (K_int M u 0 π), ← intervalIntegral.integral_add_adjacent_intervals (K_int M u 0 r)
    (K_int M u r π), le_inv_mul_iff₀ (by positivity : (0:ℝ)<2*π)]
  linarith [pi_lt_four]

lemma mass_shift (hM : 0 < M) (u v : ℝ) :
    |mass M u - mass M v| ≤ 78608 * chord u v := by
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  unfold mass
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ)<(2*π)⁻¹),
    inv_mul_le_iff₀ (by positivity : (0:ℝ)<2*π), ← intervalIntegral.integral_sub
      (K_int M u _ _) (K_int M v _ _)]
  apply (intervalIntegral.abs_integral_le_integral_abs hπ).trans
  have hh := ((K_int M u (-π) π).sub (K_int M v (-π) π)).abs
  apply (intervalIntegral.integral_mono_on hπ hh
    (((env_cont M).intervalIntegrable _ _).const_mul (39304 * chord u v))
    (fun t ht => K_shift hM u v t (abs_le.mpr ht))).trans
  rw [intervalIntegral.integral_const_mul]
  have hc : 0 ≤ chord u v := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right (env_integral M) hc,
    mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hc]

lemma mass_cont (hM : 0 < M) : Continuous (mass M) := by
  apply LipschitzWith.continuous (K := 78608)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq]
  exact (mass_shift hM x y).trans (by
    norm_num
    simpa [chord] using phase_lip x y)

lemma mass_eq (M : ℕ) (u : ℝ) :
    mass M u = ∫ v, K M u v ∂((ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))) := by
  have hp : Function.Periodic (K M u) (2*π) := by
    intro x
    simp only [K,amp, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hh := hp.intervalIntegral_add_eq (-π+u) 0
  rw [show -π+u+2*π = π+u by ring,zero_add,intervalIntegral.integral_of_le
    (by positivity : (0:ℝ) ≤ 2*π)] at hh
  rw [mass,integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal
    (by positivity : (0:ℝ) ≤ 2*π), smul_eq_mul, ← hh]
  congr 1
  simp_rw [add_comm u]
  rw [intervalIntegral.integral_comp_add_right]

end
end Beamforming.Circle
