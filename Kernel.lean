import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter
open scoped Topology

/-!
# Localization error for a rapidly decaying complex kernel

Supplement III-A, first paragraph. The observation space may be any
metric space with a finite measure. All estimates include the diagonal,
where the fractional-difference integrand is defined as zero.
-/

namespace BeamKernel

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- Weighted Cauchy–Schwarz, by integrating a nonnegative square. -/
private theorem weighted_cs {w s : E → ℝ} {M : ℝ} (hM : 0 < M)
    (hw0 : ∀ v, 0 ≤ w v) (hw : Integrable w μ) (hwM : (∫ v, w v ∂μ) ≤ M)
    (hs : Integrable (fun v => w v * s v) μ)
    (hs2 : Integrable (fun v => w v * s v ^ 2) μ) :
    (∫ v, w v * s v ∂μ) ^ 2 ≤ M * (∫ v, w v * s v ^ 2 ∂μ) := by
  let I := ∫ v, w v * s v ∂μ
  have h : (∫ v, (2 * M * I) * (w v * s v) ∂μ) ≤
      ∫ v, M ^ 2 * (w v * s v ^ 2) + I ^ 2 * w v ∂μ := by
    refine integral_mono (hs.const_mul _) ((hs2.const_mul _).add (hw.const_mul _)) ?_
    intro v
    change (2 * M * I) * (w v * s v) ≤ M ^ 2 * (w v * s v ^ 2) + I ^ 2 * w v
    linarith only [mul_nonneg (hw0 v) (sq_nonneg (M * s v - I))]
  rw [integral_add (hs2.const_mul _) (hw.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  change (2 * M * I) * I ≤ M ^ 2 * (∫ v, w v * s v ^ 2 ∂μ) + I ^ 2 * (∫ v, w v ∂μ) at h
  change I ^ 2 ≤ M * (∫ v, w v * s v ^ 2 ∂μ)
  apply (mul_le_mul_iff_right₀ hM).mp
  linarith only [h, mul_le_mul_of_nonneg_left hwM (sq_nonneg I)]

/-- At nonzero distance, one extra decay power provides a factor which
tends to zero while the fractional seminorm remains a common majorant. -/
private theorem decay_estimate {m N : ℕ} (hm : 0 < m) (hN : m < N)
    {R d a C b : ℝ} (hR : 0 < R) (hd : 0 < d) (ha : 0 ≤ a) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (h : a ≤ C * R ^ (m - 1) / (1 + R*d) ^ N) :
    R * (a * b) ≤ C * (b / d ^ m) / (1 + R*d) := by
  have hp : 0 < 1 + R*d := by positivity
  have hp' : 1 ≤ 1 + R*d := le_add_of_nonneg_right (by positivity)
  have hpow : R ^ (m - 1) * R = R ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hbase : R * a * d ^ m * (1 + R*d) ≤ C := by
    apply (mul_le_mul_iff_left₀ (pow_pos hp m)).mp
    calc
      _ = a * (1 + R*d) ^ (m+1) * (R * d ^ m) := by ring
      _ ≤ a * (1 + R*d) ^ N * (R * d ^ m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hp' hN) ha) (by positivity)
      _ ≤ C * R ^ (m - 1) * (R * d ^ m) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos hp N)).mp h) (by positivity)
      _ = C * (R * d) ^ m := by
        rw [mul_pow, ← hpow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by positivity) (le_add_of_nonneg_left zero_le_one) m) hC
  rw [le_div_iff₀ hp, ← mul_div_assoc, le_div_iff₀ (pow_pos hd m)]
  linarith only [mul_le_mul_of_nonneg_right hbase hb]

section Row

variable [IsFiniteMeasure μ]

/-- The row estimate is valid for complex kernels. It controls the norm of
the actual difference between two integrals, including the subtraction of
the observation value multiplied by the (possibly complex) row integral. -/
theorem row_estimate {K z : E → ℂ} {M A : ℝ} (hM : 0 < M)
    (hK : Measurable K) (hbound : ∀ v, ‖K v‖ ≤ A) (hz : Integrable z μ)
    (hrow : (∫ v, ‖K v‖ ∂μ) ≤ M) (u : E)
    (hvar : Integrable (fun v => ‖K v‖ * ‖z v - z u‖ ^ 2) μ) :
    ‖(∫ v, K v * z v ∂μ) - z u * (∫ v, K v ∂μ)‖ ^ 2 ≤
      M * ∫ v, ‖K v‖ * ‖z v - z u‖ ^ 2 ∂μ := by
  have hki : Integrable K μ :=
    (integrable_const A).mono' hK.aestronglyMeasurable (ae_of_all μ hbound)
  have hki' := hz.bdd_mul hK.aestronglyMeasurable (ae_of_all μ hbound)
  have hdiff : Integrable (fun v => K v * (z v - z u)) μ := by
    simp_rw [mul_sub]
    exact hki'.sub (hki.mul_const (z u))
  have hnorm := hdiff.norm
  simp_rw [norm_mul] at hnorm
  have hineq := norm_integral_le_integral_norm (μ := μ) (fun v => K v * (z v - z u))
  simp_rw [norm_mul] at hineq
  have hdiff' : (∫ v, K v * (z v - z u) ∂μ) =
      (∫ v, K v * z v ∂μ) - z u * (∫ v, K v ∂μ) := by
    simp_rw [mul_sub]
    rw [integral_sub hki' (hki.mul_const (z u))]
    refine congrArg (fun w => (∫ v, K v * z v ∂μ) - w) ?_
    exact (integral_mul_const (μ := μ) (z u) K).trans (mul_comm _ _)
  rw [← hdiff']
  refine (pow_le_pow_left₀ (norm_nonneg _) hineq 2).trans ?_
  exact weighted_cs (w := fun v => ‖K v‖) (s := fun v => ‖z v - z u‖)
    hM (fun v => norm_nonneg _) hki.norm hrow hnorm hvar

noncomputable def errorSq (μ : Measure E) (K : E → E → ℂ) (z : E → ℂ) (u : E) : ℝ :=
  ‖(∫ v, K u v * z v ∂μ) - z u * (∫ v, K u v ∂μ)‖ ^ 2

noncomputable def diffPower (K : E → E → ℂ) (z : E → ℂ) (p : E × E) : ℝ :=
  ‖K p.1 p.2‖ * ‖z p.2 - z p.1‖ ^ 2

/-- Integrated row inequality. Fubini supplies the required variance
integrability for almost every row. -/
theorem integrated_estimate {K : E → E → ℂ} {z : E → ℂ} {M A : ℝ} (hM : 0 < M)
    (hK : Measurable (Function.uncurry K)) (hbound : ∀ u v, ‖K u v‖ ≤ A)
    (hz : Integrable z μ) (hzm : Measurable z) (hrow : ∀ u, (∫ v, ‖K u v‖ ∂μ) ≤ M)
    (hvar : Integrable (diffPower K z) (μ.prod μ)) :
    Integrable (errorSq μ K z) μ ∧
      (∫ u, errorSq μ K z u ∂μ) ≤ M * (∫ p, diffPower K z p ∂μ.prod μ) := by
  have hKz : Measurable (fun p : E × E => K p.1 p.2 * z p.2) :=
    hK.mul (hzm.comp measurable_snd)
  have hmeas : Measurable (errorSq μ K z) :=
    (hKz.stronglyMeasurable.integral_prod_right'.measurable.sub
      (hzm.mul hK.stronglyMeasurable.integral_prod_right'.measurable)).norm.pow_const 2
  have hle : ∀ᵐ u ∂μ, errorSq μ K z u ≤ M * (∫ v, diffPower K z (u,v) ∂μ) := by
    filter_upwards [hvar.prod_right_ae] with u hu
    have huK : Measurable (K u) := hK.comp (measurable_const.prodMk measurable_id)
    exact row_estimate hM huK (hbound u) hz (hrow u) u hu
  have hi := hvar.integral_prod_left.const_mul M
  have herror := hi.mono_nonneg hmeas.aestronglyMeasurable
    (ae_of_all μ (fun u => show 0 ≤ errorSq μ K z u from sq_nonneg _)) hle
  refine ⟨herror, ?_⟩
  rw [integral_prod _ hvar, ← integral_const_mul]
  exact integral_mono_ae herror hi hle

end Row

section Fractional

variable [MetricSpace E]

/-- The integrand in the squared half-derivative seminorm for a sphere of
dimension m−1. Lean gives the value zero at a coincident pair. -/
noncomputable def fractional (m : ℕ) (z : E → ℂ) (p : E × E) : ℝ :=
  ‖z p.2 - z p.1‖ ^ 2 / dist p.2 p.1 ^ m

omit [MeasurableSpace E] in
theorem scaled_pointwise {m N : ℕ} (hm : 0 < m) (hN : m < N)
    {R C : ℝ} {K : E → E → ℂ} (z : E → ℂ) (hR : 0 < R) (hC : 0 ≤ C)
    (hdecay : ∀ u v, ‖K u v‖ ≤ C * R ^ (m-1) / (1 + R * dist v u) ^ N)
    (p : E × E) :
    R * diffPower K z p ≤ C * fractional m z p / (1 + R * dist p.2 p.1) := by
  by_cases hd : p.2 = p.1
  · simp [diffPower, fractional, hd]
  exact decay_estimate hm hN hR (dist_pos.mpr hd) (norm_nonneg _) hC (sq_nonneg _)
    (hdecay p.1 p.2)

/-- Dominated convergence for the scaled product integral. The diagonal
contributes zero even when the observation measure has atoms. -/
theorem difference_limit {m N : ℕ} (hm : 0 < m) (hN : m < N)
    {C : ℝ} {K : ℝ → E → E → ℂ} {z : E → ℂ}
    (hC : 0 ≤ C) (hzm : Measurable z)
    (hfrac : Integrable (fractional m z) (μ.prod μ))
    (hK : ∀ R : ℝ, 1 ≤ R → Measurable (Function.uncurry (K R)))
    (hdecay : ∀ R : ℝ, 1 ≤ R → ∀ u v,
      ‖K R u v‖ ≤ C * R ^ (m-1) / (1 + R * dist v u) ^ N) :
    (∀ R : ℝ, 1 ≤ R → Integrable (diffPower (K R) z) (μ.prod μ)) ∧
    Tendsto (fun R => R * (∫ p, diffPower (K R) z p ∂μ.prod μ)) atTop (𝓝 0) := by
  let F (R : ℝ) (p : E × E) := R * diffPower (K R) z p
  let G (p : E × E) := C * fractional m z p
  have hF (R : ℝ) (hR : 1 ≤ R) : AEStronglyMeasurable (F R) (μ.prod μ) := by
    have hdif : Measurable (fun p : E × E => z p.2 - z p.1) :=
      (hzm.comp measurable_snd).sub (hzm.comp measurable_fst)
    exact (measurable_const.mul ((hK R hR).norm.mul (hdif.norm.pow_const 2))).aestronglyMeasurable
  have hpos (R : ℝ) (hR : 1 ≤ R) (p : E × E) : 0 ≤ F R p :=
    mul_nonneg (zero_le_one.trans hR) (mul_nonneg (norm_nonneg _) (sq_nonneg _))
  have hbound (R : ℝ) (hR : 1 ≤ R) (p : E × E) : ‖F R p‖ ≤ G p := by
    rw [Real.norm_of_nonneg (hpos R hR p)]
    refine (scaled_pointwise hm hN z (zero_lt_one.trans_le hR) hC (hdecay R hR) p).trans ?_
    exact div_le_self (mul_nonneg hC (div_nonneg (sq_nonneg _)
      (pow_nonneg dist_nonneg _))) (le_add_of_nonneg_right (mul_nonneg
        (zero_le_one.trans hR) dist_nonneg))
  have hlim (p : E × E) : Tendsto (fun R => F R p) atTop (𝓝 0) := by
    by_cases hd : p.2 = p.1
    · simp [F, diffPower, hd]
    have hden : Tendsto (fun R : ℝ => 1 + R * dist p.2 p.1) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const (dist_pos.mpr hd))
    refine squeeze_zero' (g := fun R => G p / (1 + R * dist p.2 p.1)) ?_ ?_
      (tendsto_const_nhds.div_atTop hden)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact hpos R hR p
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact scaled_pointwise hm hN z (zero_lt_one.trans_le hR) hC (hdecay R hR) p
  have hG : Integrable G (μ.prod μ) := hfrac.const_mul C
  constructor
  · intro R hR
    have hfint := hG.mono' (hF R hR) (ae_of_all _ (hbound R hR))
    have hn : R ≠ 0 := (zero_lt_one.trans_le hR).ne'
    simpa only [F, mul_div_cancel_left₀ _ hn] using hfint.div_const R
  · have ht : Tendsto (fun R => ∫ p, F R p ∂μ.prod μ) atTop
        (𝓝 (∫ _ : E × E, (0 : ℝ) ∂μ.prod μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hG (ae_of_all _ hlim)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        exact hF R hR
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
        exact ae_of_all _ (hbound R hR)
    simpa only [F, integral_const_mul, integral_zero] using ht

variable [IsFiniteMeasure μ]

/-- Under row and decay bounds the squared L² error from replacing z(v)
by z(u) has order o(1/R). The hypotheses specify an ordinary measurable
representative of z and require the finite fractional difference integral.
On the finite observation sphere, square integrability implies L¹. -/
theorem localization {m N : ℕ} (hm : 0 < m) (hN : m < N)
    {M C : ℝ} {K : ℝ → E → E → ℂ} {z : E → ℂ}
    (hM : 0 < M) (hC : 0 ≤ C) (hz : Integrable z μ) (hzm : Measurable z)
    (hfrac : Integrable (fractional m z) (μ.prod μ))
    (hK : ∀ R : ℝ, 1 ≤ R → Measurable (Function.uncurry (K R)))
    (hrow : ∀ R : ℝ, 1 ≤ R → ∀ u, (∫ v, ‖K R u v‖ ∂μ) ≤ M)
    (hdecay : ∀ R : ℝ, 1 ≤ R → ∀ u v,
      ‖K R u v‖ ≤ C * R ^ (m-1) / (1 + R * dist v u) ^ N) :
    (∀ R : ℝ, 1 ≤ R → Integrable (errorSq μ (K R) z) μ) ∧
    Tendsto (fun R => R * (∫ u, errorSq μ (K R) z u ∂μ)) atTop (𝓝 0) := by
  obtain ⟨hvar, hlim⟩ := difference_limit hm hN hC hzm hfrac hK hdecay
  have hbound (R : ℝ) (hR : 1 ≤ R) (u v : E) : ‖K R u v‖ ≤ C * R ^ (m-1) := by
    have hR' : 0 ≤ R := zero_le_one.trans hR
    exact (hdecay R hR u v).trans (div_le_self (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg hR' dist_nonneg))))
  have hest (R : ℝ) (hR : 1 ≤ R) :=
    integrated_estimate hM (hK R hR) (hbound R hR) hz hzm (hrow R hR) (hvar R hR)
  refine ⟨fun R hR => (hest R hR).1, ?_⟩
  refine squeeze_zero' (g := fun R => M * (R * (∫ p, diffPower (K R) z p ∂μ.prod μ)))
    ?_ ?_ (by simpa only [mul_zero] using hlim.const_mul M)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact mul_nonneg (zero_le_one.trans hR) (integral_nonneg (fun u => sq_nonneg _))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (hest R hR).2 (zero_le_one.trans hR)


/-- Combine localization with a uniform first-order estimate of the kernel
mass. The estimate leading from tangent-plane inversion to the specific
line integral L remains an explicit hypothesis. -/
theorem approximation {m N : ℕ} (hm : 0 < m) (hN : m < N)
    {M C D : ℝ} {K : ℝ → E → E → ℂ} {z L : E → ℂ}
    (hM : 0 < M) (hC : 0 ≤ C) (hzm : Measurable z)
    (hz2 : Integrable (fun u => ‖z u‖ ^ 2) μ)
    (hfrac : Integrable (fractional m z) (μ.prod μ))
    (hK : ∀ R : ℝ, 1 ≤ R → Measurable (Function.uncurry (K R)))
    (hrow : ∀ R : ℝ, 1 ≤ R → ∀ u, (∫ v, ‖K R u v‖ ∂μ) ≤ M)
    (hdecay : ∀ R : ℝ, 1 ≤ R → ∀ u v,
      ‖K R u v‖ ≤ C * R ^ (m-1) / (1 + R * dist v u) ^ N)
    (hL : Measurable L)
    (hmass : ∀ R : ℝ, 1 ≤ R → ∀ u, ‖(∫ v, K R u v ∂μ) - L u‖ ≤ D / R) :
    Tendsto (fun R => R * (∫ u, ‖(∫ v, K R u v * z v ∂μ) - z u * L u‖ ^ 2 ∂μ))
      atTop (𝓝 0) := by
  have hz : Integrable z μ := by
    refine ((integrable_const (1 : ℝ)).add hz2).mono' hzm.aestronglyMeasurable ?_
    refine ae_of_all _ (fun u => ?_)
    change ‖z u‖ ≤ 1 + ‖z u‖ ^ 2
    linarith only [sq_nonneg (‖z u‖ - 1), sq_nonneg ‖z u‖]
  obtain ⟨hi, ht⟩ := localization hm hN hM hC hz hzm hfrac hK hrow hdecay
  let Z := ∫ u, ‖z u‖ ^ 2 ∂μ
  have ht' : Tendsto (fun R : ℝ => (2 * D ^ 2 * Z) / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (g := fun R => 2 * (R * (∫ u, errorSq μ (K R) z u ∂μ)) +
      2 * D ^ 2 * Z / R) ?_ ?_ (by simpa only [mul_zero, add_zero] using ((ht.const_mul 2).add ht'))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact mul_nonneg (zero_le_one.trans hR) (integral_nonneg (fun u => sq_nonneg _))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hR' : 0 < R := zero_lt_one.trans_le hR
  let A (u : E) := ∫ v, K R u v * z v ∂μ
  let J (u : E) := ∫ v, K R u v ∂μ
  have hA : Measurable A := by
    have hh : Measurable (fun p : E × E => K R p.1 p.2 * z p.2) :=
      (hK R hR).mul (hzm.comp measurable_snd)
    exact hh.stronglyMeasurable.integral_prod_right'.measurable
  have hle (u : E) : ‖A u - z u * L u‖ ^ 2 ≤
      2 * errorSq μ (K R) z u + (2 * (D / R) ^ 2) * ‖z u‖ ^ 2 := by
    have htri : ‖A u - z u * L u‖ ≤ ‖A u - z u * J u‖ + ‖z u * J u - z u * L u‖ := by
      simpa only [dist_eq_norm] using dist_triangle (A u) (z u * J u) (z u * L u)
    rw [← mul_sub, norm_mul] at htri
    have hb := mul_le_mul_of_nonneg_left (hmass R hR u) (norm_nonneg (z u))
    have hb' : ‖A u - z u * L u‖ ≤ ‖A u - z u * J u‖ + ‖z u‖ * (D / R) :=
      htri.trans (add_le_add_right hb _)
    refine (pow_le_pow_left₀ (norm_nonneg _) hb' 2).trans ?_
    change _ ≤ 2 * ‖A u - z u * J u‖ ^ 2 + _
    linarith only [sq_nonneg (‖A u - z u * J u‖ - ‖z u‖ * (D / R))]
  have hsum := ((hi R hR).const_mul 2).add (hz2.const_mul (2 * (D / R) ^ 2))
  have hI : Integrable (fun u => ‖A u - z u * L u‖ ^ 2) μ :=
    hsum.mono_nonneg ((hA.sub (hzm.mul hL)).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ (fun u => sq_nonneg _)) (ae_of_all _ hle)
  have hcomp := integral_mono hI hsum hle
  rw [integral_add' ((hi R hR).const_mul 2) (hz2.const_mul (2 * (D / R) ^ 2)),
    integral_const_mul, integral_const_mul] at hcomp
  refine (mul_le_mul_of_nonneg_left hcomp hR'.le).trans ?_
  exact le_of_eq (by dsimp only [Z]; field_simp)

end Fractional

end BeamKernel
