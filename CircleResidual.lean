import CircleCorrection

/-! The finite Fourier design attains an O(1/M) squared field error. -/
open MeasureTheory Real
namespace Beamforming.Circle
open Angular
noncomputable section
variable {M : ℕ} {d : ℝ → ℂ}

lemma complexK_meas (M : ℕ) : Measurable (Function.uncurry (complexK M)) :=
  Complex.measurable_ofReal.comp (K_cont M).measurable

lemma complexK_bd (M : ℕ) (u v : ℝ) : ‖complexK M u v‖ ≤ (M:ℝ) := by
  rw [complexK_norm, K]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    (pow_le_one₀ (amp_bd M u v).1 (amp_bd M u v).2)

lemma complexK_row (hM : 0 < M) (u : ℝ) :
    (∫ v, ‖complexK M u v‖ ∂azimuth) ≤ 578 := by
  simp_rw [complexK_norm]
  rw [azimuth, ← mass_eq]
  exact mass_upper hM _

lemma complexK_target (hM : 0 < M) (d : ℝ → ℂ) (u : ℝ) :
    normalized M d u * (∫ v, complexK M u v ∂azimuth) = d u := by
  have h : (∫ v, complexK M u v ∂azimuth) = (mass M u:ℂ) := by
    simp only [complexK, integral_complex_ofReal,azimuth,← mass_eq]
  rw [h,normalized, invRow, Complex.ofReal_inv]
  have hn := Complex.ofReal_ne_zero.mpr (mass_pos hM u).ne'
  field_simp

def errorConstant (d : ℝ → ℂ) : ℝ :=
  578 * C * (∫ p, major d p ∂azimuth.prod azimuth)

lemma errorConstant_nonneg (d : ℝ → ℂ) : 0 ≤ errorConstant d :=
  mul_nonneg (mul_nonneg (by norm_num) C_pos.le) (integral_nonneg (major_nn _))

lemma residual (hM : 0 < M) (hd : Measurable d) (hd2 : MemLp d 2 azimuth)
    (hhalf : Integrable (quotient d) (azimuth.prod azimuth)) :
    (∫ u, ‖(∫ v, (K M u v:ℂ) * normalized M d v ∂azimuth) - d u‖^2 ∂azimuth)
      ≤ errorConstant d / (M:ℝ) := by
  have hfi := (normalized_mem hM hd hd2).integrable (by norm_num)
  have hfm := normalized_meas hM hd
  have hi := (major_int hd2 hhalf).const_mul (C / (M:ℝ))
  have hv : Integrable (BeamKernel.diffPower (complexK M) (normalized M d))
      (azimuth.prod azimuth) := by
    refine hi.mono_nonneg ?_ ?_ (diff_control hM d)
    · exact ((complexK_meas M).norm.mul
        (((hfm.comp measurable_snd).sub (hfm.comp measurable_fst)).norm.pow_const 2)).aestronglyMeasurable
    · exact ae_of_all _ fun _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have herr := (BeamKernel.integrated_estimate (by norm_num : (0:ℝ) < 578)
    (complexK_meas M) (complexK_bd M) hfi hfm (complexK_row hM) hv).2
  simp only [BeamKernel.errorSq,complexK_target hM] at herr
  apply herr.trans
  apply (mul_le_mul_of_nonneg_left (integral_mono_ae hv hi (diff_control hM d))
    (show (0:ℝ) ≤ 578 by norm_num)).trans_eq
  unfold errorConstant
  rw [integral_const_mul]
  ring

end
end Beamforming.Circle
