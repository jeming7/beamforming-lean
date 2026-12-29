import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Real Set MeasureTheory
open scoped ENNReal
namespace Beamforming.PlanarCap
noncomputable section

/-- The parameter c is the cosine of the half aperture. -/
def sector (r c : ℝ) : Set ℂ := {z | ‖z‖ < r ∧ c * ‖z‖ < z.re}

def cap (r c : ℝ) : Set ℂ := {z | ‖z‖ < r ∧ c * r ≤ z.re}

def wedge (t m : ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹'
    regionBetween (fun x => -(m*x)) (fun x => m*x) (Ioo 0 t)

theorem sector_meas (r c : ℝ) : MeasurableSet (sector r c) :=
  (measurableSet_lt measurable_id.norm measurable_const).inter
    (measurableSet_lt (measurable_const.mul measurable_id.norm) Complex.continuous_re.measurable)

theorem cap_meas (r c : ℝ) : MeasurableSet (cap r c) :=
  (measurableSet_lt measurable_id.norm measurable_const).inter
    (measurableSet_le measurable_const Complex.continuous_re.measurable)

theorem wedge_meas (t m : ℝ) : MeasurableSet (wedge t m) :=
  (measurableSet_regionBetween (measurable_const.mul measurable_id).neg
    (measurable_const.mul measurable_id) measurableSet_Ioo).preimage
    Complex.measurableEquivRealProd.measurable

variable {r c t m : ℝ}

private theorem integral_x (ht : 0 ≤ t) : (∫ x in Ioo 0 t, x) = t^2 / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht, integral_id]
  ring

theorem wedge_area (ht : 0 < t) (hm : 0 ≤ m) :
    volume.real (wedge t m) = m*t^2 := by
  have h₁ : IntegrableOn (fun x : ℝ => m*x) (Ioo 0 t) :=
    (continuous_const.mul continuous_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h₀ : IntegrableOn (fun x : ℝ => -(m*x)) (Ioo 0 t) := h₁.neg
  have h₂ : ∀ x ∈ Ioo 0 t, -(m*x) ≤ m*x :=
    fun x hx => neg_le_self (mul_nonneg hm hx.1.le)
  rw [measureReal_def, wedge,
    Complex.volume_preserving_equiv_real_prod.measure_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding,
    Measure.volume_eq_prod, volume_regionBetween_eq_integral h₀ h₁ measurableSet_Ioo h₂]
  have hval : (∫ y in Ioo 0 t,
      ((fun x : ℝ => m*x) - (fun x => -(m*x))) y) = m*t^2 := by
    simp only [Pi.sub_apply, sub_neg_eq_add, ← two_mul, ← mul_assoc]
    rw [integral_const_mul, integral_x ht.le]
    ring
  rw [hval, ENNReal.toReal_ofReal (by positivity)]

private theorem sector_angle (hc : 0 < c) (hc1 : c < 1) (y : ℝ) (hy : y ∈ Ioo (-π) π) :
    c < cos y ↔ y ∈ Ioo (-arccos c) (arccos c) := by
  have hd : |y| ∈ Icc (0:ℝ) π := ⟨abs_nonneg _, (abs_lt.mpr hy).le⟩
  have ha : arccos c ∈ Icc (0:ℝ) π := ⟨arccos_nonneg _, arccos_le_pi _⟩
  have he := strictAntiOn_cos.lt_iff_gt ha hd
  rw [cos_arccos (by linarith : -1 ≤ c) hc1.le, cos_abs, abs_lt] at he
  exact he

theorem sector_area (hr : 0 < r) (hc : 0 < c) (hc1 : c < 1) :
    volume.real (sector r c) = r^2 * arccos c := by
  let A := Ioo 0 r ×ˢ Ioo (-arccos c) (arccos c)
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hs : A ⊆ polarCoord.target := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact ⟨hx.1, (neg_le_neg (arccos_le_pi c)).trans_lt hy.1, hy.2.trans_le (arccos_le_pi c)⟩
  have he (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
      Complex.polarCoord.symm p ∈ sector r c ↔ p ∈ A := by
    have hx : 0 < p.1 := hp.1
    have hy : p.2 ∈ Ioo (-π) π := hp.2
    have hre : (Complex.polarCoord.symm p).re = p.1 * cos p.2 := by
      simp [Complex.polarCoord_symm_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
    simp only [sector, mem_setOf_eq, Complex.norm_polarCoord_symm, abs_of_pos hx,
      hre, mul_comm c p.1, mul_lt_mul_iff_right₀ hx, sector_angle hc hc1 _ hy,
      A, mem_prod, mem_Ioo, hx, true_and]
  rw [← setIntegral_one_eq_measureReal, ← integral_indicator (sector_meas r c),
    ← Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫ p in polarCoord.target, A.indicator (fun z => z.1 * (1:ℝ)) p := by
      refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
      simp only [indicator, he p hp, smul_eq_mul, mul_ite, mul_zero]
    _ = _ := by
      rw [setIntegral_indicator hA, inter_eq_right.mpr hs, Measure.volume_eq_prod,
        setIntegral_prod_mul (fun x : ℝ => x) (fun _ : ℝ => (1:ℝ)), integral_x hr.le,
        setIntegral_one_eq_measureReal, volume_real_Ioo,
        max_eq_left (by linarith [arccos_nonneg c] : 0 ≤ arccos c - -arccos c)]
      ring


private theorem slope_iff (hc : 0 < c) (hc1 : c < 1) (z : ℂ) (hz : 0 < z.re) :
    c * ‖z‖ < z.re ↔ |z.im| < (sin (arccos c) / c) * z.re := by
  have hn : 0 ≤ sin (arccos c) := by rw [sin_arccos]; exact sqrt_nonneg _
  have he : (z.re / c)^2 = z.re^2 + (sin (arccos c) / c * z.re)^2 := by
    have hv : sin (arccos c) ^ 2 = 1 - c^2 := by
      rw [sin_arccos, sq_sqrt (by nlinarith)]
    rw [mul_pow, div_pow, div_pow, hv]
    field_simp
    ring
  rw [mul_comm c, ← lt_div_iff₀ hc, ← sq_lt_sq₀ (norm_nonneg _) (by positivity),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, he,
    ← sq_lt_sq₀ (abs_nonneg z.im) (mul_nonneg (div_nonneg hn hc.le) hz.le), sq_abs,
    ← sq z.re, ← sq z.im, add_lt_add_iff_left]

private theorem sector_partition (hc : 0 < c) (hc1 : c < 1) (r : ℝ) :
    sector r c = cap r c ∪ wedge (c*r) (sin (arccos c) / c) := by
  ext z
  change (‖z‖ < r ∧ c * ‖z‖ < z.re) ↔ (‖z‖ < r ∧ c*r ≤ z.re) ∨
    (0 < z.re ∧ z.re < c*r) ∧ -(sin (arccos c) / c * z.re) < z.im ∧
      z.im < sin (arccos c) / c * z.re
  rw [← abs_lt]
  constructor
  · rintro ⟨hz,ha⟩
    have hp := (mul_nonneg hc.le (norm_nonneg z)).trans_lt ha
    rcases le_or_gt (c*r) z.re with h | h
    · exact .inl ⟨hz,h⟩
    · exact .inr ⟨⟨hp,h⟩,(slope_iff hc hc1 z hp).mp ha⟩
  · rintro (⟨hz,ha⟩ | ⟨⟨hp,ht⟩,ha⟩)
    · exact ⟨hz,(mul_lt_mul_of_pos_left hz hc).trans_le ha⟩
    · have h := (slope_iff hc hc1 z hp).mpr ha
      exact ⟨(mul_lt_mul_iff_right₀ hc).mp (h.trans ht),h⟩

theorem sector_finite (r c : ℝ) : volume (sector r c) ≠ ∞ :=
  measure_ne_top_of_subset
    (show sector r c ⊆ Metric.ball 0 r from fun z hz => Metric.mem_ball.mpr
      (by simpa using hz.1)) measure_ball_lt_top.ne

/-- The area cut off by a perpendicular bisector at distance c r. -/
theorem cap_area (hr : 0 < r) (hc : 0 < c) (hc1 : c < 1) :
    volume.real (cap r c) = r^2 * (arccos c - sin (arccos c) * c) := by
  let m := sin (arccos c) / c
  have hm : 0 ≤ m := by unfold m; rw [sin_arccos]; positivity
  have hd : Disjoint (cap r c) (wedge (c*r) m) := by
    apply Set.disjoint_left.mpr
    exact fun z hz hw => hz.2.not_gt hw.1.2
  have hu := sector_partition hc hc1 r
  have hf := sector_finite r c
  rw [hu] at hf
  have hh := sector_area hr hc hc1
  rw [hu, measureReal_union hd (wedge_meas _ _)
    (measure_ne_top_of_subset subset_union_left hf) (measure_ne_top_of_subset subset_union_right hf),
    wedge_area (mul_pos hc hr) hm] at hh
  rw [eq_sub_of_add_eq hh]
  unfold m
  field_simp

def fraction : ℝ := 3 * √3 / (2 * π)

theorem fraction_le_one : fraction ≤ 1 := by
  have h := sin_le (show 0 ≤ π / 3 by positivity)
  rw [sin_pi_div_three] at h
  rw [fraction, div_le_iff₀ (by positivity : 0 < 2 * π)]
  linarith

private theorem chord (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ π/3) :
    fraction * x ≤ sin x := by
  let t := x / (π/3)
  have h₀ : 0 ≤ t := by unfold t; positivity
  have h₁ : t ≤ 1 := (div_le_one (by positivity : (0:ℝ) < π/3)).mpr hx'
  have h := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl,pi_pos.le⟩
    ⟨show 0 ≤ π/3 by positivity, show π/3 ≤ π by linarith [pi_pos]⟩
    (sub_nonneg.mpr h₁) h₀ (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, sin_pi_div_three] at h
  rw [show t * (π/3) = x from div_mul_cancel₀ x (by positivity)] at h
  apply le_trans _ h
  unfold t fraction
  exact le_of_eq (by field_simp)

/-- Uniform cap-to-sector comparison for every admissible neighbor. -/
theorem cap_relative (hr : 0 < r) (hc : √3 / 2 ≤ c) :
    volume.real (cap r c) ≤ (1 - fraction) * volume.real (sector r c) := by
  by_cases hc1 : c < 1
  · have hp : 0 < c := lt_of_lt_of_le (by positivity) hc
    have ha : arccos c ≤ π / 6 := by
      rw [← cos_pi_div_six] at hc
      simpa only [arccos_cos (by positivity : (0:ℝ) ≤ π/6)
        (by linarith [pi_pos] : π/6 ≤ π)] using arccos_le_arccos hc
    have hs := chord (2 * arccos c) (by linarith [arccos_nonneg c]) (by linarith)
    rw [sin_two_mul, cos_arccos (by linarith : -1 ≤ c) hc1.le] at hs
    rw [cap_area hr hp hc1, sector_area hr hp hc1]
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg r)]
  · have hempty : cap r c = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact ((Complex.re_le_norm z).trans_lt hz.1).not_ge
        ((le_mul_of_one_le_left hr.le (le_of_not_gt hc1)).trans hz.2)
    rw [hempty, measureReal_empty]
    exact mul_nonneg (sub_nonneg.mpr fraction_le_one) measureReal_nonneg

end
end Beamforming.PlanarCap
