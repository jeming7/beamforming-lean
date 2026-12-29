import Packing

/-!
# Continuous compactly supported comparison tests

Use a radial cutoff vanishing on a neighborhood of zero. This avoids a
continuity assumption there and permits singular homogeneous weights.
The outer estimate needs only the decay of the actual field.
-/
open Filter Topology MeasureTheory
open Beamforming.Rigidity
namespace Beamforming.Packing
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] {a C ε : ℝ} {W : E → ℝ}

private def ramp (a : ℝ) (x : E) : ℝ := max 0 (min 1 (2*‖x‖/a - 1))

def testCut (W : E → ℝ) (a : ℝ) (N : ℕ) (x : E) : ℝ :=
  cutoff 0 N x * (ramp a x * W x)

theorem testCut_bounds (hw : ∀ x, 0 ≤ W x) (a : ℝ) (N : ℕ) (x : E) :
    0 ≤ testCut W a N x ∧ testCut W a N x ≤ W x := by
  have h₁ : 0 ≤ ramp a x := le_max_left _ _
  have h₂ : ramp a x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have h₃ := mul_nonneg h₁ (hw x)
  exact ⟨mul_nonneg (cut_bounds 0 N x).1 h₃,
    (mul_le_of_le_one_left h₃ (cut_bounds 0 N x).2).trans (mul_le_of_le_one_left (hw x) h₂)⟩

theorem testCut_continuous (ha : 0 < a) (hc : ∀ x, x ≠ 0 → ContinuousAt W x) (N : ℕ) :
    Continuous (testCut W a N) := by
  apply (cut_continuous 0 N).mul
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    have he : (fun y => ramp a y * W y) =ᶠ[𝓝 (0 : E)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0:E) (half_pos ha)] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hz : 2*‖y‖/a - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one ha).mpr (by linarith))
      rw [ramp, max_eq_left ((min_le_right _ _).trans hz), zero_mul]
    exact continuousAt_const.congr he.symm
  · have hr : Continuous (ramp a : E → ℝ) := by unfold ramp; fun_prop
    exact hr.continuousAt.mul (hc x h)

theorem testCut_support [ProperSpace E] (W : E → ℝ) (a : ℝ) (N : ℕ) :
    HasCompactSupport (testCut W a N) :=
  cut_support 0 N (fun x => ramp a x * W x)

theorem testCut_eq (ha : 0 < a) {x : E} {N : ℕ} (h₁ : a ≤ ‖x‖) (h₂ : ‖x‖ ≤ N) :
    testCut W a N x = W x := by
  have h : 1 ≤ 2*‖x‖/a - 1 := le_sub_iff_add_le.mpr ((le_div_iff₀ ha).mpr (by linarith))
  rw [testCut, cut_limit 0 N x (by simpa using h₂), ramp, min_eq_left h, max_eq_right zero_le_one,
    one_mul, one_mul]

theorem testCut_integral [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {f : E → ℝ}
    (ha : 0 < a) (hc : ∀ x, x ≠ 0 → ContinuousAt W x) (hw : ∀ x, 0 ≤ W x)
    (hf : Integrable f μ) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hi : Integrable (fun x => W x * f x) μ) (N : ℕ) :
    (∫ x, testCut W a N x * f x ∂μ) ≤ ∫ x, W x * f x ∂μ := by
  have hle : ∀ᵐ x ∂μ, testCut W a N x * f x ≤ W x * f x :=
    hf₀.mono (fun x hx => mul_le_mul_of_nonneg_right (testCut_bounds hw a N x).2 hx)
  exact integral_mono_ae (hi.mono_nonneg
    ((testCut_continuous ha hc N).aestronglyMeasurable.mul hf.1)
    (hf₀.mono (fun x hx => mul_nonneg (testCut_bounds hw a N x).1 hx)) hle) hi hle

variable [NormedSpace ℝ E]

/-- Uniform pointwise upper envelope on each compact rescaled annulus. -/
def AnnularEstimate (m : ℕ) (P W : E → ℝ) : Prop :=
  ∀ a b ε : ℝ, 0 < a → 0 < b → 0 < ε → ∀ᶠ t : ℝ in atTop,
    ∀ x : E, a*t ≤ ‖x‖ → ‖x‖ ≤ b*t → t^(m-1) * P x ≤ W (t⁻¹ • x) + ε

variable {m : ℕ} {P : E → ℝ}

theorem outside_estimate (hm : 1 < m) (hC : 0 < C)
    (hp : ∀ x, P x ≤ C / (1+‖x‖)^(m-1))
    (hw : ∀ x, 0 ≤ W x) (he : AnnularEstimate m P W)
    (ha : 0 < a) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ t : ℝ in atTop,
      ∀ x, a*t ≤ ‖x‖ → t^(m-1) * P x ≤ testCut W a N (t⁻¹ • x) + ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (C / ε))
  have hn := (le_max_left _ _).trans_lt hN
  have hn' : 0 < (N : ℝ) := zero_lt_one.trans hn
  have hb := (le_max_right _ _).trans_lt hN
  refine ⟨N, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), he a N ε ha hn' hε] with t ht hh
  intro x hx
  by_cases h : ‖x‖ ≤ (N:ℝ)*t
  · have hnrm : ‖t⁻¹ • x‖ = ‖x‖ / t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div]
    rw [testCut_eq (x := t⁻¹ • x) (N := N) ha (by rw [hnrm]; exact (le_div_iff₀ ht).mpr hx)
      (by rw [hnrm]; exact (div_le_iff₀ ht).mpr h)]
    exact hh x hx h
  · have hnt : (N:ℝ)*t ≤ 1 + ‖x‖ := (le_of_not_ge h).trans (le_add_of_nonneg_left zero_le_one)
    calc
      _ ≤ t^(m-1) * (C / ((N:ℝ)*t)^(m-1)) :=
        mul_le_mul_of_nonneg_left ((hp x).trans (div_le_div_of_nonneg_left hC.le
          (by positivity) (pow_le_pow_left₀ (by positivity) hnt _))) (by positivity)
      _ = C / (N:ℝ)^(m-1) := by rw [mul_pow]; field_simp
      _ ≤ ε := (div_le_iff₀ (by positivity : 0 < (N:ℝ)^(m-1))).mpr
        ((div_le_iff₀' hε).mp (hb.le.trans (le_self_pow₀ hn.le (by omega))))
      _ ≤ _ := le_add_of_nonneg_left (testCut_bounds hw a N _).1

end
end Beamforming.Packing
