import Lift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Uniform bounds for incomplete circular oscillatory integrals

The derivative of the phase is proportional to sine. On the first quadrant
we integrate by parts away from zero and integrate the derivative of the
reciprocal sine exactly. Reflections and translations then control every
azimuthal subarc. No asymptotic expansion is needed.
-/

open Real MeasureTheory Set
open scoped Interval

namespace Beamforming.Arc
noncomputable section

def wave (t x : ℝ) : ℂ := phase (t * cos x)

theorem continuous_wave (t : ℝ) : Continuous (wave t) := by
  unfold wave phase
  fun_prop

theorem norm_wave (t x : ℝ) : ‖wave t x‖ = 1 := phase_unit _

private theorem first_quadrant {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ π / 2) (t : ℝ) :
    |t| * ‖∫ x in a..b, wave t x‖ ≤ 2 / sin a := by
  let u : ℝ → ℝ := fun x => -(sin x)⁻¹
  let du : ℝ → ℝ := fun x => cos x / sin x ^ 2
  let dw : ℝ → ℂ := fun x => -((t : ℂ) * Complex.I) * (sin x : ℂ) * wave t x
  have spos (x : ℝ) (hx : x ∈ [[a,b]]) : 0 < sin x := by
    rw [uIcc_of_le hab] at hx
    exact sin_pos_of_pos_of_lt_pi (ha.trans_le hx.1)
      ((hx.2.trans hb).trans_lt (by linarith [pi_pos]))
  have hu (x : ℝ) (hx : x ∈ [[a,b]]) : HasDerivAt u (du x) x := by
    rw [show du x = -(-cos x / sin x ^ 2) by unfold du; ring]
    exact ((hasDerivAt_sin x).inv (spos x hx).ne').neg
  have hw (x : ℝ) (_hx : x ∈ [[a,b]]) : HasDerivAt (wave t) (dw x) x := by
    unfold dw wave phase
    convert (((hasDerivAt_cos x).const_mul t).ofReal_comp.mul_const Complex.I).cexp using 1
    push_cast
    ring
  have hdu : ContinuousOn du [[a,b]] :=
    continuous_cos.continuousOn.div (continuous_sin.pow 2).continuousOn
      (fun x hx => pow_ne_zero _ (spos x hx).ne')
  have hdui := hdu.intervalIntegrable (μ := volume)
  have hdwi : IntervalIntegrable dw volume a b := by
    apply Continuous.intervalIntegrable
    unfold dw
    have := continuous_wave t
    fun_prop
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x => (u x : ℂ)) (u' := fun x => (du x : ℂ))
    (fun x hx => (hu x hx).ofReal_comp) hw
    (Complex.continuous_ofReal.comp_continuousOn hdu |>.intervalIntegrable) hdwi
  have simplifyL : (∫ x in a..b, (u x : ℂ) * dw x) =
      ((t : ℂ) * Complex.I) * ∫ x in a..b, wave t x := by
    refine Eq.trans ?_ (intervalIntegral.integral_const_mul (a := a) (b := b)
      (μ := volume) ((t : ℂ) * Complex.I) (wave t))
    apply intervalIntegral.integral_congr
    intro x hx
    have hs : (sin x : ℂ) ≠ 0 := by exact_mod_cast (spos x hx).ne'
    dsimp [u,dw]
    rw [Complex.ofReal_neg, Complex.ofReal_inv]
    field_simp
  have rem : ‖∫ x in a..b, (du x : ℂ) * wave t x‖ ≤ u b - u a := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hu hdui]
    apply intervalIntegral.norm_integral_le_of_norm_le hab _ hdui
    exact ae_of_all _ (fun x hx => by
      have hdu0 : 0 ≤ du x := div_nonneg (cos_nonneg_of_mem_Icc
        ⟨by linarith [hx.1, pi_pos], hx.2.trans hb⟩) (sq_nonneg _)
      rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdu0])
  have endpt (x : ℝ) (hx : x ∈ [[a,b]]) : ‖(u x : ℂ) * wave t x‖ = -u x := by
    rw [norm_mul, norm_wave, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr (spos x hx).le))
  have ident : ((t : ℂ) * Complex.I) * (∫ x in a..b, wave t x) =
      (u b : ℂ) * wave t b - (u a : ℂ) * wave t a -
        ∫ x in a..b, (du x : ℂ) * wave t x := simplifyL.symm.trans ibp
  have bd := norm_sub_le ((u b : ℂ) * wave t b - (u a : ℂ) * wave t a)
      (∫ x in a..b, (du x : ℂ) * wave t x)
  rw [← ident, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one] at bd
  have be := norm_sub_le ((u b : ℂ) * wave t b) ((u a : ℂ) * wave t a)
  rw [endpt _ right_mem_uIcc, endpt _ left_mem_uIcc] at be
  calc
    _ ≤ -u b + -u a + (u b - u a) := bd.trans (add_le_add be rem)
    _ = _ := by unfold u; ring

private theorem quadrant_prefix {x : ℝ} (hx : 0 ≤ x) (hpi : x ≤ π / 2) (t : ℝ) :
    √|t| * ‖∫ y in (0:ℝ)..x, wave t y‖ ≤ 1 + π := by
  let r := √|t|
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have near (b : ℝ) (hb : 0 ≤ b) : ‖∫ y in (0:ℝ)..b, wave t y‖ ≤ b := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := wave t) (a := 0) (b := b) (C := 1) (fun y _ => (norm_wave _ _).le)
    simpa [abs_of_nonneg hb] using h
  change r * _ ≤ _
  rcases le_or_gt (r*x) 1 with hsmall | hbig
  · exact (mul_le_mul_of_nonneg_left (near x hx) hr).trans
      (by linarith [pi_pos])
  have hr' : 0 < r := lt_of_le_of_ne hr (by intro hz; rw [← hz] at hbig; linarith)
  let a := r⁻¹
  have ha : 0 < a := inv_pos.mpr hr'
  have hae : r * a = 1 := mul_inv_cancel₀ hr'.ne'
  have hax : a ≤ x := (mul_le_mul_iff_right₀ hr').mp (by linarith)
  have hb := first_quadrant ha hax hpi t
  have hs : 0 < sin a := sin_pos_of_pos_of_lt_pi ha
    ((hax.trans hpi).trans_lt (by linarith [pi_pos]))
  have he : 2 / sin a ≤ r * π := by
    rw [div_le_iff₀ hs]
    have htrig := (div_mul_eq_mul_div (2 : ℝ) π a).symm.le.trans
      (Real.mul_le_sin ha.le (hax.trans hpi))
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ pi_pos).mp htrig) hr
    linarith
  have htail : r * ‖∫ y in a..x, wave t y‖ ≤ π := by
    apply (mul_le_mul_iff_right₀ hr').mp
    rw [← mul_assoc, ← sq, show r ^ 2 = |t| from Real.sq_sqrt (abs_nonneg _)]
    exact hb.trans he
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_wave t).intervalIntegrable 0 a)
    ((continuous_wave t).intervalIntegrable a x)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hr).trans
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left (near a ha.le) hr).trans_eq hae) htail

private theorem half_prefix {x : ℝ} (hx : 0 ≤ x) (hpi : x ≤ π) (t : ℝ) :
    √|t| * ‖∫ y in (0:ℝ)..x, wave t y‖ ≤ 3 * (1 + π) := by
  rcases le_or_gt x (π/2) with h | h
  · linarith [quadrant_prefix hx h t, pi_pos]
  have he : (∫ y in π/2..x, wave t y) = ∫ y in π-x..π/2, wave (-t) y := by
    have hr := intervalIntegral.integral_comp_sub_left
      (a := π-x) (b := π/2) (wave t) π
    rw [show π - (π/2) = π/2 by ring, sub_sub_cancel] at hr
    rw [← hr]
    apply intervalIntegral.integral_congr
    intro y _
    simp [wave, Real.cos_pi_sub]
  have p := quadrant_prefix (sub_nonneg.mpr hpi) (by linarith : π-x ≤ π/2) (-t)
  have q := quadrant_prefix pi_div_two_pos.le le_rfl (-t)
  rw [abs_neg] at p q
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_wave t).intervalIntegrable 0 (π/2))
    ((continuous_wave t).intervalIntegrable (π/2) x), he,
    show (∫ y in π-x..π/2, wave (-t) y) =
        (∫ y in 0..π/2, wave (-t) y) - (∫ y in 0..π-x, wave (-t) y) from
      eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_wave (-t)).intervalIntegrable 0 (π-x))
        ((continuous_wave (-t)).intervalIntegrable (π-x) (π/2)))]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)).trans
  rw [mul_add]
  refine le_trans (add_le_add (quadrant_prefix pi_div_two_pos.le le_rfl t)
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _))) ?_
  rw [mul_add]
  linarith

private theorem pos_prefix {x : ℝ} (hx : 0 ≤ x) (hpi : x ≤ 3 * π) (t : ℝ) :
    √|t| * ‖∫ y in (0:ℝ)..x, wave t y‖ ≤ 9 * (1 + π) := by
  have step (b s : ℝ) :
      √|s| * ‖∫ y in (0:ℝ)..b, wave s y‖ ≤
        3 * (1 + π) + √|s| * ‖∫ y in (0:ℝ)..b-π, wave (-s) y‖ := by
    have he : (∫ y in π..b, wave s y) = ∫ y in (0:ℝ)..b-π, wave (-s) y := by
      have hr := intervalIntegral.integral_comp_add_right
        (a := 0) (b := b-π) (wave s) π
      rw [zero_add, sub_add_cancel] at hr
      rw [← hr]
      apply intervalIntegral.integral_congr
      intro y _
      simp [wave, Real.cos_add_pi]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_wave s).intervalIntegrable 0 π)
      ((continuous_wave s).intervalIntegrable π b), he]
    apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)).trans
    rw [mul_add]
    exact add_le_add (half_prefix pi_pos.le le_rfl s) le_rfl
  rcases le_or_gt x π with h | h
  · linarith [half_prefix hx h t, pi_pos]
  apply (step x t).trans
  rcases le_or_gt (x-π) π with hh | hh
  · have h₁ := half_prefix (sub_nonneg.mpr h.le) hh (-t)
    rw [abs_neg] at h₁
    linarith [pi_pos]
  have h₂ := step (x-π) (-t)
  rw [abs_neg, neg_neg] at h₂
  linarith [half_prefix (sub_nonneg.mpr hh.le) (by linarith : x-π-π ≤ π) t]

private theorem bounded_prefix {x : ℝ} (hpi : |x| ≤ 3 * π) (t : ℝ) :
    √|t| * ‖∫ y in (0:ℝ)..x, wave t y‖ ≤ 9 * (1 + π) := by
  rcases le_total 0 x with hx | hx
  · exact pos_prefix hx ((le_abs_self _).trans hpi) t
  have h := pos_prefix (neg_nonneg.mpr hx) ((neg_le_abs _).trans hpi) t
  have he : (∫ y in (0:ℝ)..-x, wave t y) = ∫ y in x..0, wave t y := by
    have hr := intervalIntegral.integral_comp_neg (a := 0) (b := -x) (wave t)
    rw [neg_neg, neg_zero] at hr
    simpa only [wave, cos_neg] using hr
  rw [he, intervalIntegral.integral_symm, norm_neg] at h
  exact h

theorem arc_decay {a b : ℝ} (ha : |a| ≤ 3 * π) (hb : |b| ≤ 3 * π) (t : ℝ) :
    √|t| * ‖∫ y in a..b, wave t y‖ ≤ 18 * (1 + π) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_wave t).intervalIntegrable a 0)
    ((continuous_wave t).intervalIntegrable 0 b)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.sqrt_nonneg _)).trans
  rw [mul_add, intervalIntegral.integral_symm 0 a, norm_neg]
  linarith [bounded_prefix ha t, bounded_prefix hb t]

end
end Beamforming.Arc
