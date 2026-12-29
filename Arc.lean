import Angular
import ArcDecay
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# A decaying physical test for every nonzero L² target

The uniform law is normalized Lebesgue measure on (0,2π]. Half-lines
generate the Borel sets, so their indicators cannot all be orthogonal
to a nonzero target. A half-line restricts to a single azimuthal arc.
-/

namespace Beamforming.Angular
noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace ENNReal

def azimuth : Measure ℝ :=
  (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))

instance azimuth_probability : IsProbabilityMeasure azimuth where
  measure_univ := by
    rw [azimuth, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      smul_eq_mul, ENNReal.inv_mul_cancel _ ENNReal.ofReal_ne_top]
    exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * π)).ne'

private theorem azimuth_Iic (b : ℝ) (f : ℝ → ℂ) :
    (∫ x in Iic b, f x ∂azimuth) =
      (2 * π)⁻¹ • ∫ x in Ioc 0 (min (2 * π) b), f x := by
  rw [azimuth, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioc_inter_Iic, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * π)]
  rfl

theorem nonzero_arc {d : Lp ℂ 2 azimuth} (hd : d ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 2 * π ∧ (∫ x in Iic b, d x ∂azimuth) ≠ 0 := by
  by_contra! hall
  have hi : Integrable d azimuth := (Lp.memLp d).integrable (by norm_num)
  have hz (b : ℝ) : (∫ x in Iic b, d x ∂azimuth) = 0 := by
    rcases le_or_gt b 0 with hb | hb
    · rw [azimuth_Iic, Ioc_eq_empty_of_le ((min_le_right _ _).trans hb)]
      simp
    · have hh := hall (min (2*π) b) (lt_min (by positivity) hb) (min_le_left _ _)
      rw [azimuth_Iic, min_eq_right (min_le_left _ _)] at hh
      rw [azimuth_Iic]
      exact hh
  have ht : (∫ x, d x ∂azimuth) = 0 := by
    have hh := hz (2*π)
    rw [azimuth_Iic, min_self] at hh
    have hnorm (f : ℝ → ℂ) : (∫ x, f x ∂azimuth) =
        (2 * π)⁻¹ • ∫ x in Ioc 0 (2 * π), f x := by
      rw [azimuth, integral_smul_measure, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * π)]
      rfl
    rw [hnorm]
    exact hh
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (range Iic) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)
  have hallsets : ∀ s : Set ℝ, MeasurableSet s → (∫ x in s, d x ∂azimuth) = 0 := by
    refine MeasurableSpace.induction_on_inter
      (C := fun s _ => (∫ x in s, d x ∂azimuth) = 0)
      hgen isPiSystem_Iic (by simp) ?_ ?_ ?_
    · rintro _ ⟨b,rfl⟩
      exact hz b
    · intro s hs ih
      have hh := integral_add_compl hs hi
      rwa [ih, zero_add, ht] at hh
    · intro sets hdis hmeas ih
      rw [integral_iUnion hmeas hdis hi.integrableOn]
      simp [ih]
  apply hd
  apply Lp.ext
  exact (hi.ae_eq_zero_of_forall_setIntegral_eq_zero
    (fun s hs _ => hallsets s hs)).trans (Lp.coeFn_zero _ _ _).symm

private theorem planar_arc_bound {q b : ℝ} (hq : 0 < q) (hb : 0 ≤ b) (hb' : b ≤ 2 * π)
    (p : Plane) :
    ‖∫ x in (0:ℝ)..b, planar q p x‖ ^ 2 * (1 + radius p) ≤
      (2 * π)^2 + (18 * (1+π))^2 / q := by
  let z : ℂ := ⟨p.1,p.2⟩
  have he (x : ℝ) : planar q p x = Arc.wave (q * ‖z‖) (x - z.arg) := by
    unfold planar Arc.wave projection
    congr 1
    rw [cos_sub]
    change q * (z.re * cos x + z.im * sin x) = _
    calc
      _ = q * ((‖z‖ * cos z.arg) * cos x + (‖z‖ * sin z.arg) * sin x) := by
        rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      _ = _ := by ring
  have heq : (∫ x in (0:ℝ)..b, planar q p x) =
      ∫ x in 0-z.arg..b-z.arg, Arc.wave (q * ‖z‖) x := by
    rw [← intervalIntegral.integral_comp_sub_right]
    apply intervalIntegral.integral_congr
    exact fun x _ => he x
  have ha := Complex.abs_arg_le_pi z
  have h0 : |0-z.arg| ≤ 3*π := by rw [zero_sub, abs_neg]; linarith [pi_pos]
  have h1 : |b-z.arg| ≤ 3*π :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg hb]; linarith)
  have hos := Arc.arc_decay h0 h1 (q * ‖z‖)
  rw [← heq] at hos
  have hs := pow_le_pow_left₀ (by positivity) hos 2
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _), abs_of_nonneg (by positivity : 0 ≤ q * ‖z‖)] at hs
  have hrad : radius p ≤ ‖z‖ := max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
  have htriv := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := planar q p) (a := 0) (b := b) (C := 1) (fun _ _ => (phase_unit _).le)
  rw [one_mul, sub_zero, abs_of_nonneg hb] at htriv
  rw [mul_add, mul_one]
  apply add_le_add (pow_le_pow_left₀ (norm_nonneg _) (htriv.trans hb') _)
  rw [le_div_iff₀ hq]
  nlinarith only [hs, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrad hq.le) (sq_nonneg ‖∫ x in (0:ℝ)..b, planar q p x‖)]

/-- The test and constant required by the fixed-height lower bound are
obtained from the target alone, for every positive horizontal wavenumber. -/
theorem arc_test {q : ℝ} (hq : 0 < q) {d : Lp ℂ 2 azimuth} (hd : d ≠ 0) :
    ∃ (z : Lp ℂ 2 azimuth) (K : ℝ), 0 < K ∧ 0 < ‖⟪z,d⟫_ℂ‖ ∧
      ∀ p, power z (planarL2 azimuth q p) ≤ K / (1 + radius p) := by
  obtain ⟨b,hb,hb',hc⟩ := nonzero_arc hd
  let z : Lp ℂ 2 azimuth :=
    indicatorConstLp 2 measurableSet_Iic (measure_ne_top azimuth (Iic b)) (1 : ℂ)
  refine ⟨z, ((2 * π)⁻¹)^2 * ((2*π)^2 + (18 * (1+π))^2 / q), by positivity, ?_, ?_⟩
  · unfold z
    rw [L2.inner_indicatorConstLp_one]
    exact norm_pos_iff.mpr hc
  intro p
  unfold power z
  rw [norm_inner_symm, L2.inner_indicatorConstLp_one]
  have he : (∫ x in Iic b, planarL2 azimuth q p x ∂azimuth) =
      ∫ x in Iic b, planar q p x ∂azimuth := by
    exact integral_congr_ae (ae_restrict_of_ae (planar_mem azimuth q p).coeFn_toLp)
  have hr : 0 ≤ radius p := (abs_nonneg _).trans (le_max_left _ _)
  erw [he]
  rw [azimuth_Iic, min_eq_right hb', ← intervalIntegral.integral_of_le hb.le,
    Complex.real_smul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2*π)⁻¹), mul_pow,
    le_div_iff₀ (by linarith : 0 < 1 + radius p), mul_assoc]
  exact mul_le_mul_of_nonneg_left (planar_arc_bound hq hb.le hb' p) (sq_nonneg _)

private theorem slab_nonempty {δ H : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H) (n : ℕ) :
    ∃ X : Slab n, inSlab Set.univ δ H X := by
  let P : Fin n → Plane := fun i => ((i.val : ℝ)*δ, 0)
  refine ⟨(P, fun _ => 0), fun _ => Set.mem_univ _, fun _ => ⟨le_rfl, hH⟩, ?_⟩
  intro i j hij
  have hstep (a b : Fin n) (hab : a < b) :
      δ^2 ≤ ((b.val : ℝ)*δ - (a.val : ℝ)*δ)^2 := by
    have hb : (a.val : ℝ)+1 ≤ (b.val : ℝ) := by
      exact_mod_cast (show a.val + 1 ≤ b.val from hab)
    exact pow_le_pow_left₀ hδ.le (by linarith [mul_le_mul_of_nonneg_right hb hδ.le]) 2
  simp only [Height.sqDist, P, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
  rcases lt_or_gt_of_ne hij with hij' | hij'
  · rw [sub_sq_comm]
    exact hstep i j hij'
  · exact hstep j i hij'

/-- At fixed elevation and height, every positive team size obeys the
inverse-square-root lower bound. Neither angular regularity beyond L²
nor any assumption on the existence of a good design is needed. -/
theorem physical_fixed_height_lower {δ H χ k α : ℝ} (hδ : 0 < δ)
    (hH : 0 ≤ H) (hc : 0 < χ) (hk : 0 < k) (hα : |α| < π / 2)
    {d : Lp ℂ 2 azimuth} (hd : d ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      c / Real.sqrt n ≤ optimum χ d (inSlab (n := n) Set.univ δ H)
        (physicalL2 azimuth k α) := by
  have hq := mul_pos hk (Real.cos_pos_of_mem_Ioo (abs_lt.mp hα))
  obtain ⟨z,K,hK,hzd,hdecay⟩ := arc_test hq hd
  obtain ⟨L,hL,hpow⟩ := slab_power hδ hH
    (planarL2 azimuth (k * Real.cos α)) z hK hdecay
  have hz : z ≠ 0 := by
    intro he
    simp [he] at hzd
  let D := ‖z‖^2 + χ*L
  have hD : 0 < D := by unfold D; positivity
  refine ⟨‖⟪z,d⟫_ℂ‖^2 / D, by positivity, ?_⟩
  intro n hn
  obtain ⟨X,hX⟩ := slab_nonempty hδ hH n
  have hone : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  have hr : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hone
  rw [physical_optimum]
  have hi := interval hc d z hz (inSlab (n := n) Set.univ δ H)
    (fun Y => lifted k α Y.2 (planarL2 azimuth (k * Real.cos α) ∘ Y.1))
    (M := L * Real.sqrt n) (fun Y hY => hpow Y k α hY.2) X hX (fun _ => 0)
  refine le_trans ?_ hi.1
  rw [div_div]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by have := norm_pos_iff.mpr hz; positivity)
  unfold D
  linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg ‖z‖)]

end
end Beamforming.Angular
