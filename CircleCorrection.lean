import Arc
import CircleRows
import Kernel

/-! H^{1/2} targets on the uniform circle. The seminorm uses Euclidean
chord distance. No continuity of the target or derivative in L² is required. -/
open MeasureTheory Real Set
namespace Beamforming.Circle
open Angular
noncomputable section
variable {M : ℕ} {d : ℝ → ℂ}

def quotient (d : ℝ → ℂ) (p : ℝ × ℝ) :=
  ‖d p.2 - d p.1‖^2 / (chord p.1 p.2)^2

def major (d : ℝ → ℂ) (p : ℝ × ℝ) := quotient d p + ‖d p.1‖^2

def invRow (M : ℕ) (u : ℝ) := (mass M u)⁻¹

def normalized (M : ℕ) (d : ℝ → ℂ) (u : ℝ) : ℂ := (invRow M u:ℂ) * d u

def L : ℝ := 4096^2 * 78608
def C : ℝ := 128 * L^2

lemma L_ge : 4096 ≤ L := by unfold L; norm_num
lemma L_pos : 0 < L := lt_of_lt_of_le (by norm_num) L_ge
lemma C_pos : 0 < C := by unfold C; have := L_pos; positivity

lemma mass_pos (hM : 0 < M) (u : ℝ) : 0 < mass M u :=
  lt_of_lt_of_le (by norm_num) (mass_lower hM u)

lemma inv_bounds (hM : 0 < M) (u : ℝ) : 0 ≤ invRow M u ∧ invRow M u ≤ 4096 := by
  rw [invRow]
  refine ⟨inv_nonneg.mpr (mass_pos hM u).le,?_⟩
  rw [inv_le_comm₀ (mass_pos hM u) (by norm_num),← one_div]
  exact mass_lower hM u

lemma inv_shift (hM : 0 < M) (u v : ℝ) :
    |invRow M v - invRow M u| ≤ L * chord u v := by
  have he : invRow M v - invRow M u =
      invRow M u * invRow M v * (mass M u - mass M v) := by
    have hu := mass_pos hM u
    have hv := mass_pos hM v
    unfold invRow
    field_simp
  obtain ⟨hu,hu'⟩ := inv_bounds hM u
  obtain ⟨hv,hv'⟩ := inv_bounds hM v
  rw [he,abs_mul,abs_of_nonneg (mul_nonneg hu hv)]
  calc
    _ ≤ 4096 * 4096 * (78608 * chord u v) :=
      mul_le_mul (mul_le_mul hu' hv' hv (by norm_num)) (mass_shift hM _ _) (abs_nonneg _)
        (by norm_num)
    _ = _ := by unfold L; ring

lemma normalized_meas (hM : 0 < M) (hd : Measurable d) : Measurable (normalized M d) :=
  (Complex.measurable_ofReal.comp (mass_cont hM).measurable.inv).mul hd

lemma normalized_bound (hM : 0 < M) (d : ℝ → ℂ) (u : ℝ) :
    ‖normalized M d u‖ ≤ 4096 * ‖d u‖ := by
  rw [normalized,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_bounds hM u).1]
  exact mul_le_mul_of_nonneg_right (inv_bounds hM u).2 (norm_nonneg _)

lemma normalized_mem (hM : 0 < M) (hd : Measurable d) (hd2 : MemLp d 2 azimuth) :
    MemLp (normalized M d) 2 azimuth := by
  refine (hd2.const_mul (4096:ℂ)).mono (normalized_meas hM hd).aestronglyMeasurable ?_
  refine ae_of_all _ fun u => ?_
  rw [norm_mul,show ‖(4096:ℂ)‖ = 4096 by norm_num]
  exact normalized_bound hM _ _

lemma normalized_norm (hM : 0 < M) (hd : Measurable d) (hd2 : MemLp d 2 azimuth) :
    ‖(normalized_mem hM hd hd2).toLp (normalized M d)‖ ≤ 4096 * ‖hd2.toLp d‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(normalized_mem hM hd hd2).coeFn_toLp,hd2.coeFn_toLp] with u hu hv
  rw [hu,hv]
  exact normalized_bound hM _ _

lemma diff_bound (hM : 0 < M) (d : ℝ → ℂ) (u v : ℝ) :
    ‖normalized M d v - normalized M d u‖^2 ≤
      2 * L^2 * (‖d v-d u‖^2 + (chord u v)^2*‖d u‖^2) := by
  have he : normalized M d v - normalized M d u =
      (invRow M v:ℂ) * (d v - d u) + ((invRow M v - invRow M u:ℝ):ℂ) * d u := by
    unfold normalized
    rw [Complex.ofReal_sub]
    ring
  rw [he]
  have h := norm_add_le ((invRow M v:ℂ) * (d v - d u))
    (((invRow M v - invRow M u:ℝ):ℂ) * d u)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (inv_bounds hM v).1]
  have hl := L_pos
  have hc : 0 ≤ chord u v := norm_nonneg _
  obtain ⟨hv0,hv⟩ := inv_bounds hM v
  calc
    _ ≤ (L*‖d v - d u‖ + (L*chord u v)*‖d u‖)^2 := by
      gcongr
      · exact hv.trans L_ge
      · exact inv_shift hM _ _
    _ ≤ _ := by linarith only [sq_nonneg (L*‖d v - d u‖ - L*chord u v*‖d u‖)]

lemma az_support : ∀ᵐ x ∂azimuth, x ∈ Ioc 0 (2*π) := by
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _

lemma chord_ne {u v : ℝ} (hu : u ∈ Ioc 0 (2*π)) (hv : v ∈ Ioc 0 (2*π)) (hne : v ≠ u) :
    chord u v ≠ 0 := by
  have ha : 0 < |(u-v)/2| := abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr hne.symm) two_ne_zero)
  have hb : |(u-v)/2| < π := abs_lt.mpr (by constructor <;>
    linarith [hu.1,hu.2,hv.1,hv.2])
  rw [chord,phase_chord,Real.abs_sin_eq_sin_abs_of_abs_le_pi hb.le]
  exact (mul_pos zero_lt_two (sin_pos_of_pos_of_lt_pi ha hb)).ne'

lemma major_nn (d : ℝ → ℂ) (p : ℝ × ℝ) : 0 ≤ major d p := by
  unfold major quotient; positivity

lemma major_int (hd2 : MemLp d 2 azimuth)
    (hhalf : Integrable (quotient d) (azimuth.prod azimuth)) :
    Integrable (major d) (azimuth.prod azimuth) :=
  hhalf.add (((memLp_two_iff_integrable_sq_norm hd2.1).mp hd2).comp_fst azimuth)

def complexK (M : ℕ) (u v : ℝ) := (K M u v : ℂ)

lemma complexK_norm (M : ℕ) (u v : ℝ) : ‖complexK M u v‖ = K M u v := by
  rw [complexK,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (K_nonneg _ _ _)]

lemma diff_control (hM : 0 < M) (d : ℝ → ℂ) :
    ∀ᵐ p ∂azimuth.prod azimuth, BeamKernel.diffPower (complexK M) (normalized M d) p ≤
      (C / M) * major d p := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae az_support,
    Measure.quasiMeasurePreserving_snd.ae az_support] with p hu hv
  have hc := C_pos
  unfold BeamKernel.diffPower
  rw [complexK_norm]
  by_cases he : p.2 = p.1
  · rw [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (by positivity) (major_nn d _)
  have hd := chord_ne hu hv he
  have e : ‖d p.2-d p.1‖^2 + (chord p.1 p.2)^2*‖d p.1‖^2 =
      (chord p.1 p.2)^2 * major d p := by
    unfold major quotient
    rw [mul_add,mul_div_cancel₀ _ (pow_ne_zero 2 hd)]
  apply (mul_le_mul_of_nonneg_left (diff_bound hM d _ _) (K_nonneg M p.1 p.2)).trans
  rw [e,div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (M:ℝ))]
  unfold C
  linarith only [mul_le_mul_of_nonneg_right (K_chord hM p.1 p.2)
    (mul_nonneg (sq_nonneg L) (major_nn d p))]

end
end Beamforming.Circle
