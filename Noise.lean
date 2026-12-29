import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

/-!
# The stochastic model behind equation (1)

The proof splits complex variance into its real and imaginary components.
Each is additive for pairwise independent square-integrable random variables.
No independence across observation directions is required.
-/

namespace BeamNoise

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}

private noncomputable def cVar (X : Ω → ℂ) (ρ : Measure Ω) : ℝ :=
  variance (fun ω => (X ω).re) ρ + variance (fun ω => (X ω).im) ρ

private theorem re_mem {X : Ω → ℂ} (hX : MemLp X 2 ρ) :
    MemLp (fun ω => (X ω).re) 2 ρ := hX.re

private theorem im_mem {X : Ω → ℂ} (hX : MemLp X 2 ρ) :
    MemLp (fun ω => (X ω).im) 2 ρ := hX.im

private theorem decompose (b : ℂ) : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

variable [IsProbabilityMeasure ρ]

private theorem cVar_sub {X : Ω → ℂ} (hX : MemLp X 2 ρ) :
    cVar X ρ = (∫ ω, ‖X ω‖ ^ 2 ∂ρ) - ‖∫ ω, X ω ∂ρ‖ ^ 2 := by
  have hR := re_mem hX
  have hI := im_mem hX
  have hreal : (∫ ω, (X ω).re ∂ρ) = (∫ ω, X ω ∂ρ).re :=
    integral_re (hX.integrable one_le_two)
  have himag : (∫ ω, (X ω).im ∂ρ) = (∫ ω, X ω ∂ρ).im :=
    integral_im (hX.integrable one_le_two)
  rw [cVar, variance_eq_sub hR, variance_eq_sub hI]
  simp only [Pi.pow_apply, decompose]
  rw [hreal, himag, integral_add hR.integrable_sq hI.integrable_sq]
  ring

private theorem cVar_translate {X : Ω → ℂ} (hX : MemLp X 2 ρ) (d : ℂ) :
    cVar (fun ω => X ω - d) ρ = cVar X ρ := by
  simp only [cVar, Complex.sub_re, Complex.sub_im]
  rw [variance_sub_const (re_mem hX).1, variance_sub_const (im_mem hX).1]

variable {n : ℕ}

omit [IsProbabilityMeasure ρ] in
private theorem cVar_additive {X : Fin n → Ω → ℂ}
    (hX : ∀ i, MemLp (X i) 2 ρ)
    (hind : ∀ i j, i ≠ j → IndepFun (X i) (X j) ρ) :
    cVar (fun ω => ∑ i, X i ω) ρ = ∑ i, cVar (X i) ρ := by
  have hrs : variance (∑ i, fun ω => (X i ω).re) ρ =
      ∑ i, variance (fun ω => (X i ω).re) ρ := by
    apply IndepFun.variance_sum (fun i _ => re_mem (hX i))
    exact fun i _ j _ hij => (hind i j hij).comp Complex.continuous_re.measurable
      Complex.continuous_re.measurable
  have his : variance (∑ i, fun ω => (X i ω).im) ρ =
      ∑ i, variance (fun ω => (X i ω).im) ρ := by
    apply IndepFun.variance_sum (fun i _ => im_mem (hX i))
    exact fun i _ j _ hij => (hind i j hij).comp Complex.continuous_im.measurable
      Complex.continuous_im.measurable
  simp only [cVar, Complex.re_sum, Complex.im_sum, Finset.sum_add_distrib]
  rw [← hrs, ← his]
  have hR : (fun ω => ∑ i, (X i ω).re) = ∑ i, fun ω => (X i ω).re :=
    by funext ω; simp only [Finset.sum_apply]
  have hI : (fun ω => ∑ i, (X i ω).im) = ∑ i, fun ω => (X i ω).im :=
    by funext ω; simp only [Finset.sum_apply]
  rw [hR,hI]

/-- Bias and power for a finite sum of independent complex signals. -/
theorem independent_bias {X : Fin n → Ω → ℂ} (d : ℂ)
    (hX : ∀ i, MemLp (X i) 2 ρ)
    (hind : ∀ i j, i ≠ j → IndepFun (X i) (X j) ρ) :
    (∫ ω, ‖(∑ i, X i ω) - d‖ ^ 2 ∂ρ) =
      ‖(∑ i, ∫ ω, X i ω ∂ρ) - d‖ ^ 2 +
        ∑ i, ((∫ ω, ‖X i ω‖ ^ 2 ∂ρ) - ‖∫ ω, X i ω ∂ρ‖ ^ 2) := by
  have hsum := memLp_finset_sum Finset.univ (f := X) (fun i _ => hX i)
  have hd : MemLp (fun ω => (∑ i, X i ω) - d) 2 ρ := hsum.sub (memLp_const _)
  have hc := (cVar_sub hd).symm.trans ((cVar_translate hsum d).trans (cVar_additive hX hind))
  have hmean : (∫ ω, (∑ i, X i ω) - d ∂ρ) = (∑ i, ∫ ω, X i ω ∂ρ) - d := by
    rw [integral_sub (hsum.integrable one_le_two) (integrable_const d),
      integral_finset_sum _ (f := X) (fun i _ => (hX i).integrable one_le_two)]
    simp
  rw [hmean] at hc
  simp_rw [fun i => cVar_sub (hX i)] at hc
  exact sub_eq_iff_eq_add'.mp hc

/-- Equation (1) at one direction. Pairwise independence suffices. -/
theorem pointwise {ζ : Fin n → Ω → ℂ} {γ : ℂ} {m₂ : ℝ}
    (w g : Fin n → ℂ) (d : ℂ) (hγ : γ ≠ 0) (hvar : ‖γ‖ ^ 2 < m₂)
    (hg : ∀ i, ‖g i‖ = 1) (hζ : ∀ i, MemLp (ζ i) 2 ρ)
    (hmean : ∀ i, (∫ ω, ζ i ω ∂ρ) = γ)
    (hm₂ : ∀ i, (∫ ω, ‖ζ i ω‖ ^ 2 ∂ρ) = m₂)
    (hind : ∀ i j, i ≠ j → IndepFun (ζ i) (ζ j) ρ) :
    (∫ ω, ‖(∑ i, w i * ζ i ω * g i) - d‖ ^ 2 ∂ρ) =
      ‖(∑ i, (γ * w i) * g i) - d‖ ^ 2 +
        (∑ i, ‖γ * w i‖ ^ 2) / (‖γ‖ ^ 2 / (m₂ - ‖γ‖ ^ 2)) := by
  let X (i : Fin n) (ω : Ω) := w i * ζ i ω * g i
  have hX (i : Fin n) : MemLp (X i) 2 ρ := ((hζ i).const_mul (w i)).mul_const (g i)
  have hfun (i : Fin n) : Measurable (fun a : ℂ => w i * a * g i) :=
    (measurable_const.mul measurable_id).mul measurable_const
  have hXI (i j : Fin n) (hij : i ≠ j) : IndepFun (X i) (X j) ρ :=
    (hind i j hij).comp (hfun i) (hfun j)
  have hXm (i : Fin n) : (∫ ω, X i ω ∂ρ) = (γ * w i) * g i := by
    have e : (∫ ω, w i * ζ i ω ∂ρ) = w i * (∫ ω, ζ i ω ∂ρ) :=
      integral_const_mul (μ := ρ) _ (ζ i)
    have e' : (∫ ω, X i ω ∂ρ) = (∫ ω, w i * ζ i ω ∂ρ) * g i :=
      integral_mul_const (μ := ρ) (g i) (fun ω => w i * ζ i ω)
    rw [e', e, hmean, mul_comm (w i) γ]
  have hXs (i : Fin n) : (∫ ω, ‖X i ω‖ ^ 2 ∂ρ) = ‖w i‖ ^ 2 * m₂ := by
    simp_rw [X, norm_mul, hg i, mul_one, mul_pow]
    rw [integral_const_mul, hm₂]
  rw [independent_bias d hX hXI, Finset.sum_div]
  simp_rw [hXm, hXs]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [norm_mul _ (g i), hg i, mul_one, norm_mul γ, mul_pow]
  have hn : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  have hv : 0 < m₂ - ‖γ‖ ^ 2 := sub_pos.mpr hvar
  field_simp

/-- Equation (1) for an arbitrary probability distribution of directions.
Joint measurability makes the random-field integral meaningful. Integrability
of the squared residual on the product is proved below before swapping the
expectation and the angular integral. -/
theorem expected_error {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ]
    {ζ : E → Fin n → Ω → ℂ} {γ : ℂ} {m₂ : ℝ}
    (w : Fin n → ℂ) (g : Fin n → E → ℂ) (d : E → ℂ)
    (hγ : γ ≠ 0) (hvar : ‖γ‖ ^ 2 < m₂)
    (hd : MemLp d 2 μ) (hdm : Measurable d)
    (hg : ∀ i u, ‖g i u‖ = 1) (hgm : ∀ i, Measurable (g i))
    (hζm : ∀ i, Measurable (fun p : E × Ω => ζ p.1 i p.2))
    (hζ : ∀ u i, MemLp (ζ u i) 2 ρ)
    (hmean : ∀ u i, (∫ ω, ζ u i ω ∂ρ) = γ)
    (hm₂ : ∀ u i, (∫ ω, ‖ζ u i ω‖ ^ 2 ∂ρ) = m₂)
    (hind : ∀ u, iIndepFun (ζ u) ρ) :
    (∫ ω, ∫ u, ‖(∑ i, w i * ζ u i ω * g i u) - d u‖ ^ 2 ∂μ ∂ρ) =
      (∫ u, ‖(∑ i, (γ * w i) * g i u) - d u‖ ^ 2 ∂μ) +
        (∑ i, ‖γ * w i‖ ^ 2) / (‖γ‖ ^ 2 / (m₂ - ‖γ‖ ^ 2)) := by
  let F (u : E) (ω : Ω) := ‖(∑ i, w i * ζ u i ω * g i u) - d u‖ ^ 2
  let A (u : E) := ‖(∑ i, (γ * w i) * g i u) - d u‖ ^ 2
  let V := (∑ i, ‖γ * w i‖ ^ 2) / (‖γ‖ ^ 2 / (m₂ - ‖γ‖ ^ 2))
  have he (u : E) : (∫ ω, F u ω ∂ρ) = A u + V :=
    pointwise w (fun i => g i u) (d u) hγ hvar (fun i => hg i u)
      (hζ u) (hmean u) (hm₂ u) (fun i j hij => (hind u).indepFun hij)
  have hmem (i : Fin n) : MemLp (g i) 2 μ := by
    refine (memLp_const (1 : ℂ)).of_le (hgm i).aestronglyMeasurable ?_
    exact ae_of_all _ (fun u => by simp [hg i u])
  have hA : Integrable A μ := by
    have ha : MemLp (fun u => (∑ i, (γ * w i) * g i u) - d u) 2 μ :=
      (memLp_finset_sum Finset.univ (f := fun i u => (γ * w i) * g i u)
        (fun i _ => (hmem i).const_mul _)).sub hd
    exact (memLp_two_iff_integrable_sq_norm ha.1).mp ha
  have hF (u : E) : Integrable (F u) ρ := by
    have hi : MemLp (fun ω => (∑ i, w i * ζ u i ω * g i u) - d u) 2 ρ :=
      (memLp_finset_sum Finset.univ (f := fun i ω => w i * ζ u i ω * g i u)
        (fun i _ => ((hζ u i).const_mul _).mul_const _)).sub (memLp_const _)
    exact (memLp_two_iff_integrable_sq_norm hi.1).mp hi
  have hFm : Measurable (Function.uncurry F) := by
    have hf : Measurable (fun p : E × Ω => ∑ i, w i * ζ p.1 i p.2 * g i p.1) :=
      Finset.measurable_sum _ (fun i _ =>
        (measurable_const.mul (hζm i)).mul ((hgm i).comp measurable_fst))
    exact (hf.sub (hdm.comp measurable_fst)).norm.pow_const 2
  have hi : Integrable (Function.uncurry F) (μ.prod ρ) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).mpr ⟨ae_of_all _ hF, ?_⟩
    have hnorm (u : E) (ω : Ω) : ‖Function.uncurry F (u, ω)‖ = F u ω :=
      Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [hnorm, he]
    exact hA.add (integrable_const V)
  change (∫ ω, ∫ u, F u ω ∂μ ∂ρ) = (∫ u, A u ∂μ) + V
  rw [← integral_integral_swap hi]
  simp_rw [he]
  rw [integral_add hA (integrable_const V)]
  simp

end BeamNoise
