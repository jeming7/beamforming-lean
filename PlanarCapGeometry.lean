import PlanarCapArea
import Mathlib.Analysis.Complex.Isometry

/-! # Geometry of the caps removed by neighboring centers

A rigid motion places the first center at zero and the second on the
positive real axis. A common point of two open sectors would give a
boundary point of one disk in the interiors of two others. The squared
distance identity excludes even this boundary configuration.
-/
open Real Set MeasureTheory
open scoped ENNReal
namespace Beamforming.PlanarCap
noncomputable section

private def bearing (v : ℂ) : Circle :=
  if h : v = 0 then 1 else
    ⟨(‖v‖ : ℂ) / v, mem_sphere_zero_iff_norm.mpr
      (by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr h)])⟩

private theorem along (v : ℂ) : rotation (bearing v) v = (‖v‖ : ℂ) := by
  by_cases h : v = 0
  · simp [h]
  · rw [rotation_apply, bearing, dif_neg h]
    exact div_mul_cancel₀ _ h

def frame (x y z : ℂ) := rotation (bearing (y-x)) (z-x)

theorem frame_mp (x y : ℂ) : MeasurePreserving (frame x y) volume volume := by
  have h : MeasurePreserving (fun z : ℂ => z-x) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℂ) (-x)
  exact (rotation (bearing (y-x))).measurePreserving.comp h

theorem frame_norm (x y z : ℂ) : ‖frame x y z‖ = ‖z-x‖ := by
  rw [frame, LinearIsometryEquiv.norm_map]

theorem frame_distance (x y z : ℂ) :
    ‖z-y‖^2 = ‖z-x‖^2 + ‖y-x‖^2 - 2 * ‖y-x‖ * (frame x y z).re := by
  have h : ‖z-y‖ = ‖frame x y z - (‖y-x‖ : ℂ)‖ := by
    rw [frame, ← along (y-x), ← map_sub, LinearIsometryEquiv.norm_map, sub_sub_sub_cancel_right]
  rw [h, ← frame_norm x y z]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

def ratio (r : ℝ) (x y : ℂ) := ‖y-x‖ / (2*r)
def cut (r : ℝ) (x y : ℂ) := frame x y ⁻¹' cap r (ratio r x y)
def fan (r : ℝ) (x y : ℂ) := frame x y ⁻¹' sector r (ratio r x y)

theorem cut_meas (r : ℝ) (x y : ℂ) : MeasurableSet (cut r x y) :=
  (cap_meas _ _).preimage (frame_mp _ _).measurable

theorem fan_meas (r : ℝ) (x y : ℂ) : MeasurableSet (fan r x y) :=
  (sector_meas _ _).preimage (frame_mp _ _).measurable

theorem fan_ball (r : ℝ) (x y : ℂ) : fan r x y ⊆ Metric.ball x r := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm, ← frame_norm x y z]
  exact hz.1

theorem cut_ball (r : ℝ) (x y : ℂ) : cut r x y ⊆ Metric.ball x r := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm, ← frame_norm x y z]
  exact hz.1

variable {r : ℝ} {x y w z : ℂ}

theorem cut_relative (hr : 0 < r) (hxy : √3*r ≤ ‖y-x‖) :
    volume.real (cut r x y) ≤ (1 - fraction) * volume.real (fan r x y) := by
  rw [measureReal_def, cut, (frame_mp x y).measure_preimage (cap_meas _ _).nullMeasurableSet,
    measureReal_def, fan, (frame_mp x y).measure_preimage (sector_meas _ _).nullMeasurableSet]
  exact cap_relative hr ((le_div_iff₀ (by positivity : 0 < 2*r)).mpr (by linarith))

theorem mem_cut (hr : 0 < r) (hxy : √3*r ≤ ‖y-x‖)
    (hz : z ∈ Metric.ball x r) (hzy : ‖z-y‖ ≤ ‖z-x‖) : z ∈ cut r x y := by
  have hp : 0 < ‖y-x‖ := lt_of_lt_of_le (by positivity) hxy
  have h := pow_le_pow_left₀ (norm_nonneg _) hzy 2
  rw [frame_distance x y z] at h
  refine ⟨by rw [frame_norm]; simpa [Metric.mem_ball,dist_eq_norm] using hz, ?_⟩
  rw [ratio, show ‖y-x‖ / (2*r) * r = ‖y-x‖ / 2 by field_simp]
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [h]

def endpoint (r : ℝ) (x z : ℂ) := (r / ‖z-x‖) • (z-x) + x

theorem fan_endpoint (hr : 0 < r) (hxy : √3*r ≤ ‖y-x‖) (hz : z ∈ fan r x y) :
    ‖endpoint r x z - x‖ = r ∧ ‖endpoint r x z - y‖ < r := by
  have hp : 0 < ‖y-x‖ := lt_of_lt_of_le (by positivity) hxy
  have h : ‖y-x‖ / (2*r) * ‖frame x y z‖ < (frame x y z).re := hz.2
  rw [frame_norm] at h
  have hn : 0 < ‖z-x‖ := by
    by_contra! ht
    have hf := Complex.re_le_norm (frame x y z)
    rw [frame_norm] at hf
    rw [le_antisymm ht (norm_nonneg _)] at h hf
    linarith
  have he : ‖endpoint r x z - x‖ = r := by
    rw [endpoint, add_sub_cancel_right, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hr hn), div_mul_cancel₀ _ hn.ne']
  refine ⟨he, (sq_lt_sq₀ (norm_nonneg _) hr.le).mp ?_⟩
  rw [frame_distance x y, he]
  have hf : frame x y (endpoint r x z) = (r / ‖z-x‖) • frame x y z := by
    rw [frame, endpoint, add_sub_cancel_right, map_smul, frame]
  rw [hf, Complex.smul_re, smul_eq_mul]
  have hlt : ‖y-x‖ < 2 * (r / ‖z-x‖ * (frame x y z).re) := by
    field_simp at h ⊢
    linarith only [h]
  linarith only [mul_lt_mul_of_pos_left hlt hp]

/-- Three separated points cannot meet this closed/open/open configuration. -/
theorem no_triple (hr : 0 < r) (hxy : √3*r ≤ ‖y-x‖) (hxw : √3*r ≤ ‖w-x‖)
    (hyw : √3*r ≤ ‖w-y‖) (hx : ‖z-x‖ = r) (hy : ‖z-y‖ < r) (hw : ‖z-w‖ < r) :
    False := by
  have hs : (√3*r)^2 = 3*r^2 := by rw [mul_pow, sq_sqrt (by norm_num)]
  have h₁ := pow_le_pow_left₀ (by positivity) hxy 2
  have h₂ := pow_le_pow_left₀ (by positivity) hxw 2
  have h₃ := pow_le_pow_left₀ (by positivity) hyw 2
  rw [hs] at h₁ h₂ h₃
  have ha := congrArg (fun t : ℝ => t^2) hx
  have hb := (sq_lt_sq₀ (norm_nonneg _) hr.le).mpr hy
  have hc := (sq_lt_sq₀ (norm_nonneg _) hr.le).mpr hw
  have hv : ‖y-x‖^2 + ‖w-x‖^2 + ‖w-y‖^2 + ‖x + y + w - 3*z‖^2 =
      3 * (‖z-x‖^2 + ‖z-y‖^2 + ‖z-w‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im]
    norm_num
    ring
  linarith only [h₁,h₂,h₃,ha,hb,hc,hv,sq_nonneg ‖x+y+w-3*z‖]

theorem fan_disjoint (hr : 0 < r) (hxy : √3*r ≤ ‖y-x‖) (hxw : √3*r ≤ ‖w-x‖)
    (hyw : √3*r ≤ ‖w-y‖) : Disjoint (fan r x y) (fan r x w) := by
  apply Set.disjoint_left.mpr
  intro z hy hw
  obtain ⟨h₀,h₁⟩ := fan_endpoint hr hxy hy
  exact no_triple hr hxy hxw hyw h₀ h₁ (fan_endpoint hr hxw hw).2

end
end Beamforming.PlanarCap
