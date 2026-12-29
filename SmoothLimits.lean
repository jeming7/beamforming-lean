import PolarInterval

/-! Continuity of the dual pairing and the squared angular envelope norm. -/

open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ENNReal
open Beamforming.Profile
noncomputable section
namespace Beamforming.Polar

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {A : Ω → Ω}

def magnitude (z : Lp ℂ q μ) : Lp ℝ q μ :=
  lipschitzWith_one_norm.compLp norm_zero z

def pairMagnitude (hA : MeasurePreserving A μ μ) (z : Lp ℂ q μ) : Lp ℝ q μ :=
  magnitude z + Lp.compMeasurePreserving A hA (magnitude z)

lemma pairMagnitude_continuous (hA : MeasurePreserving A μ μ) :
    Continuous (pairMagnitude (q := q) hA) := by
  have hc : Continuous (magnitude (μ := μ) (q := q)) :=
    lipschitzWith_one_norm.continuous_compLp norm_zero
  exact hc.add ((Lp.isometry_compMeasurePreserving hA).continuous.comp hc)

omit [Fact (1 ≤ q)] in
lemma pairMagnitude_ae (hA : MeasurePreserving A μ μ)
    {z : Lp ℂ q μ} {f : Ω → ℂ} (hz : z =ᵐ[μ] f) :
    pairMagnitude hA z =ᵐ[μ] envelope A f := by
  have hm : (magnitude z) =ᵐ[μ] (fun u => ‖f u‖) := by
    refine (lipschitzWith_one_norm.coeFn_compLp norm_zero z).trans ?_
    filter_upwards [hz] with u hu
    simp [hu]
  refine (Lp.coeFn_add (magnitude z) (Lp.compMeasurePreserving A hA (magnitude z))).trans ?_
  filter_upwards [hm, Lp.coeFn_compMeasurePreserving (magnitude z) hA,
    hA.quasiMeasurePreserving.ae hm] with u hu hcomp hu'
  change magnitude z u + Lp.compMeasurePreserving A hA (magnitude z) u = _
  rw [hu,hcomp,Function.comp_apply,hu']
  rfl

omit [Fact (1 ≤ q)] in
lemma pairMagnitude_sq (hq0 : q ≠ 0) (hq : q ≠ ∞) (hA : MeasurePreserving A μ μ)
    {z : Lp ℂ q μ} {f : Ω → ℂ} (hz : z =ᵐ[μ] f) :
    ‖pairMagnitude hA z‖ ^ 2 = lpSq μ q.toReal (envelope A f) := by
  have hi : (∫ u, ‖pairMagnitude hA z u‖ ^ q.toReal ∂μ) =
      ∫ u, envelope A f u ^ q.toReal ∂μ := by
    apply integral_congr_ae
    filter_upwards [pairMagnitude_ae hA hz] with u hu
    rw [hu, Real.norm_of_nonneg (show 0 ≤ envelope A f u by unfold envelope; positivity)]
  have hnn : 0 ≤ ∫ u, envelope A f u ^ q.toReal ∂μ :=
    integral_nonneg fun u => Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _
  rw [Lp.norm_def, (Lp.memLp _).eLpNorm_eq_integral_rpow_norm hq0 hq, hi,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_mul_natCast hnn, lpSq]
  rw [div_eq_mul_inv, mul_comm q.toReal⁻¹]
  norm_num

variable [IsProbabilityMeasure μ]

def inL2 (hq : 2 ≤ q) (z : Lp ℂ q μ) : Lp ℂ 2 μ :=
  ((Lp.memLp z).mono_exponent hq).toLp z

omit [Fact (1 ≤ q)] in
lemma inL2_ae (hq : 2 ≤ q) (z : Lp ℂ q μ) : inL2 hq z =ᵐ[μ] z :=
  ((Lp.memLp z).mono_exponent hq).coeFn_toLp

lemma inL2_continuous (hq : 2 ≤ q) :
    Continuous (inL2 (μ := μ) hq) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, inL2, ← MemLp.toLp_sub]
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub x y)]
  have h := (Lp.memLp x).sub (Lp.memLp y)
  exact ENNReal.toReal_mono h.2.ne (eLpNorm_le_eLpNorm_of_exponent_le hq h.1)

omit [Fact (1 ≤ q)] in
lemma inL2_pairing (hq : 2 ≤ q) (d : Lp ℂ 2 μ)
    {z : Lp ℂ q μ} {f : Ω → ℂ} (hz : z =ᵐ[μ] f) :
    ⟪inL2 hq z,d⟫_ℂ = ∫ u, conj (f u) * d u ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(inL2_ae hq z).trans hz] with u hu
  rw [hu, RCLike.inner_apply, mul_comm]

end Beamforming.Polar
end
