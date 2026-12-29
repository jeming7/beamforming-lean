import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The density selection and no-escape steps in the spacing argument

Work with real densities over an arbitrary reference measure. We prove the
bathtub principle with a strict threshold, including uniqueness, allowing the
competing mass to be less than one. The convergence result below uses only
vague subsequential compactness with the stated density and power estimates.
-/

open Filter Topology MeasureTheory
namespace Beamforming.Rigidity

noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {W f : X → ℝ} {ν τ : ℝ}

/-- Unit mass at the density cap on the strict superlevel set. -/
def filled (W : X → ℝ) (ν τ : ℝ) (x : X) : ℝ := if τ < W x then ν else 0

/-- The hypotheses on the threshold and the power profile. In particular
the weighted integral is required only on the superlevel region. -/
structure Threshold (μ : Measure X) (W : X → ℝ) (ν τ : ℝ) : Prop where
  positive : 0 < τ
  cap : 0 < ν
  measurable : Measurable W
  nonneg : ∀ᵐ x ∂μ, 0 ≤ W x
  null_level : μ {x | W x = τ} = 0
  integrable : Integrable (filled W ν τ) μ
  unit_mass : (∫ x, filled W ν τ x ∂μ) = 1
  finite_power : Integrable (fun x => W x * filled W ν τ x) μ

/-- Feasible densities, allowing loss of mass at infinity. -/
structure Admissible (μ : Measure X) (ν : ℝ) (f : X → ℝ) : Prop where
  integrable : Integrable f μ
  bounds : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ ν
  budget : (∫ x, f x ∂μ) ≤ 1

theorem Threshold.admissible (T : Threshold μ W ν τ) :
    Admissible μ ν (filled W ν τ) := by
  refine ⟨T.integrable, ae_of_all _ ?_, T.unit_mass.le⟩
  intro x
  unfold filled
  split <;> simp [T.cap.le]

/-- Integrability of the weighted competitor follows from its mass budget,
the pointwise cap and integrability of the weighted optimal density. -/
theorem weighted_integrable (T : Threshold μ W ν τ) (A : Admissible μ ν f) :
    Integrable (fun x => W x * f x) μ := by
  have h := T.finite_power.add (A.integrable.const_mul τ)
  apply h.mono_nonneg (T.measurable.aestronglyMeasurable.mul A.integrable.aestronglyMeasurable)
  · filter_upwards [T.nonneg, A.bounds] with x hw hf
    exact mul_nonneg hw hf.1
  · filter_upwards [T.nonneg, A.bounds] with x hw hf
    change W x * f x ≤ W x * filled W ν τ x + τ * f x
    by_cases hx : τ < W x
    · rw [filled, if_pos hx]
      exact (mul_le_mul_of_nonneg_left hf.2 hw).trans
        (le_add_of_nonneg_right (mul_nonneg T.positive.le hf.1))
    · rw [filled, if_neg hx, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt hx) hf.1

/-- The pointwise deficit after subtracting the mass term. -/
def penalty (W f : X → ℝ) (ν τ : ℝ) (x : X) : ℝ :=
  (W x - τ) * (filled W ν τ x - f x)

theorem penalty_nonneg (W : X → ℝ) (τ : ℝ) (A : Admissible μ ν f) :
    ∀ᵐ x ∂μ, 0 ≤ penalty W f ν τ x := by
  filter_upwards [A.bounds] with x hx
  unfold penalty filled
  split
  next h => exact mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hx.2)
  next h =>
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_gt h)) (sub_nonpos.mpr hx.1)

/-- Exact integral decomposition into loss inside and outside the superlevel
region, together with the cost of any missing mass. -/
theorem penalty_formula (T : Threshold μ W ν τ) (A : Admissible μ ν f) :
    Integrable (penalty W f ν τ) μ ∧
    (∫ x, penalty W f ν τ x ∂μ) =
      ((∫ x, W x * filled W ν τ x ∂μ) - (∫ x, W x * f x ∂μ)) -
        τ * (1 - (∫ x, f x ∂μ)) := by
  have hcomp := weighted_integrable T A
  have h1 := T.finite_power.sub hcomp
  have h2 := (T.integrable.sub A.integrable).const_mul τ
  have form : penalty W f ν τ = fun x =>
      (W x * filled W ν τ x - W x * f x) - τ * (filled W ν τ x - f x) := by
    funext x
    unfold penalty
    ring
  rw [form]
  refine ⟨h1.sub h2, ?_⟩
  have h1' : Integrable (fun x => W x * filled W ν τ x - W x * f x) μ := h1
  have h2' : Integrable (fun x => τ * (filled W ν τ x - f x)) μ := h2
  rw [integral_sub h1' h2', integral_sub T.finite_power hcomp, integral_const_mul,
    integral_sub T.integrable A.integrable, T.unit_mass]

theorem bathtub (T : Threshold μ W ν τ) (A : Admissible μ ν f) :
    (∫ x, W x * f x ∂μ) + τ * (1 - (∫ x, f x ∂μ))
      ≤ ∫ x, W x * filled W ν τ x ∂μ := by
  have h := integral_nonneg_of_ae (penalty_nonneg W τ A)
  rw [(penalty_formula T A).2] at h
  linarith

/-- The only way to attain the optimal power is equality of densities
almost everywhere. This conclusion also rules out loss of mass. -/
theorem equality_iff (T : Threshold μ W ν τ) (A : Admissible μ ν f) :
    ((∫ x, W x * filled W ν τ x ∂μ) ≤ (∫ x, W x * f x ∂μ)) ↔
      f =ᵐ[μ] filled W ν τ := by
  constructor
  · intro sat
    have nonneg := penalty_nonneg W τ A
    have hn := integral_nonneg_of_ae nonneg
    obtain ⟨hi, he⟩ := penalty_formula T A
    have hz : (∫ x, penalty W f ν τ x ∂μ) = 0 := by
      have hm := mul_nonneg T.positive.le (sub_nonneg.mpr A.budget)
      linarith
    have ae_zero := (integral_eq_zero_iff_of_nonneg_ae nonneg hi).mp hz
    have ae_ne : ∀ᵐ x ∂μ, W x ≠ τ := by
      rw [ae_iff]
      simpa only [not_not] using T.null_level
    filter_upwards [ae_zero, ae_ne] with x hx hne
    have hx' : (W x - τ) * (filled W ν τ x - f x) = 0 := hx
    exact (eq_of_sub_eq_zero ((mul_eq_zero.mp hx').resolve_left (sub_ne_zero.mpr hne))).symm
  · intro he
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp only [hx]

section Convergence

variable [MetricSpace X] [ProperSpace X] [BorelSpace X]
  {Y : (n : ℕ) → Fin (n+1) → X} {k : ℕ → ℕ}

/-- The arrays are already rescaled. Index n denotes n+1 agents, so the
empirical average is always defined and has total mass one. -/
def empirical (Y : (n : ℕ) → Fin (n+1) → X) (n : ℕ) (φ : X → ℝ) : ℝ :=
  (∑ i, φ (Y n i)) / ((n+1 : ℕ) : ℝ)

/-- Vague convergence along the integer map k. -/
def VagueAlong (μ : Measure X) (Y : (n : ℕ) → Fin (n+1) → X) (k : ℕ → ℕ) (f : X → ℝ) :
    Prop :=
  ∀ φ : X → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun n => empirical Y (k n) φ) atTop (𝓝 (∫ x, φ x * f x ∂μ))

private theorem pos_count (n : ℕ) : 0 < ((n+1 : ℕ) : ℝ) := by
  exact_mod_cast (Nat.zero_lt_succ n)

omit [MeasurableSpace X] [MetricSpace X] [ProperSpace X] [BorelSpace X] in
theorem empirical_mono (Y : (n : ℕ) → Fin (n+1) → X) (n : ℕ)
    {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : empirical Y n φ ≤ empirical Y n ψ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h (Y n i)) (pos_count n).le

omit [MeasurableSpace X] [MetricSpace X] [ProperSpace X] [BorelSpace X] in
theorem empirical_shift (Y : (n : ℕ) → Fin (n+1) → X) (n : ℕ) (C : ℝ) (φ : X → ℝ) :
    empirical Y n (fun x => C + φ x) = C + empirical Y n φ ∧
    empirical Y n (fun x => C - φ x) = C - empirical Y n φ := by
  have h := (pos_count n).ne'
  simp only [empirical, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div, sub_div, mul_div_cancel_left₀ _ h,
    and_self]

/-- A cutoff equal to one in the closed ball of radius n, and zero outside
the ball of radius n+1. Properness gives compact support. -/
def cutoff (o : X) (n : ℕ) (x : X) : ℝ :=
  max 0 (min 1 ((n : ℝ) + 1 - dist x o))

omit [MeasurableSpace X] [ProperSpace X] [BorelSpace X] in
theorem cut_bounds (o : X) (n : ℕ) (x : X) :
    0 ≤ cutoff o n x ∧ cutoff o n x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

omit [MeasurableSpace X] [ProperSpace X] [BorelSpace X] in
theorem cut_continuous (o : X) (n : ℕ) : Continuous (cutoff o n) :=
  continuous_const.max (continuous_const.min
    (continuous_const.sub (continuous_id.dist continuous_const)))

omit [MeasurableSpace X] [BorelSpace X] in
theorem cut_support (o : X) (n : ℕ) (φ : X → ℝ) :
    HasCompactSupport (fun x => cutoff o n x * φ x) := by
  apply HasCompactSupport.intro' (isCompact_closedBall o ((n : ℝ) + 1))
    Metric.isClosed_closedBall
  intro x hx
  have h := lt_of_not_ge (mt Metric.mem_closedBall.mpr hx)
  rw [cutoff, max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h.le)), zero_mul]

omit [MeasurableSpace X] [ProperSpace X] [BorelSpace X] in
theorem cut_limit (o : X) (n : ℕ) (x : X) (h : dist x o ≤ (n : ℝ)) :
    cutoff o n x = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1 - dist x o), max_eq_right zero_le_one]

omit [ProperSpace X] in
/-- Compactly supported tests approximate a bounded nonnegative continuous
function from below in the limiting integral. -/
theorem cut_integral (o : X) (hf : Integrable f μ) (φ : X → ℝ)
    (hc : Continuous φ) {C : ℝ} (h : ∀ x, 0 ≤ φ x ∧ φ x ≤ C) :
    Tendsto (fun n => ∫ x, (cutoff o n x * φ x) * f x ∂μ) atTop
      (𝓝 (∫ x, φ x * f x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence
    (F := fun n x => (cutoff o n x * φ x) * f x)
    (f := fun x => φ x * f x) (fun x => C * ‖f x‖) ?_ (hf.norm.const_mul C) ?_ ?_
  · intro n
    exact ((cut_continuous o n).mul hc).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro n
    apply ae_of_all
    intro x
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (cut_bounds o n x).1 (h x).1)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (h x).1 (cut_bounds o n x).2).trans (h x).2) (norm_nonneg _)
  · apply ae_of_all
    intro x
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist x o))]
      with n hn
    rw [cut_limit o n x hn, one_mul]

/-- Lower semicontinuity of the integral of a nonnegative bounded continuous
function for vague convergence of empirical measures. -/
theorem VagueAlong.lower (v : VagueAlong μ Y k f) (hf : Integrable f μ)
    (φ : X → ℝ) (hc : Continuous φ) {C : ℝ} (h : ∀ x, 0 ≤ φ x ∧ φ x ≤ C)
    (a : ℝ) (ha : a < ∫ x, φ x * f x ∂μ) :
    ∀ᶠ n in atTop, a < empirical Y (k n) φ := by
  let o := Y 0 ⟨0, Nat.zero_lt_succ 0⟩
  obtain ⟨r, hr⟩ := ((tendsto_order.mp (cut_integral o hf φ hc h)).1 a ha).exists
  have ht := v _ ((cut_continuous o r).mul hc) (cut_support o r φ)
  filter_upwards [(tendsto_order.mp ht).1 a hr] with n hn
  exact lt_of_lt_of_le hn (empirical_mono Y _ fun x =>
    mul_le_of_le_one_left (h x).1 (cut_bounds o r x).2)

/-- Vague convergence to a density of mass one implies convergence on all
bounded continuous real tests. Apply the preceding estimate to C + φ and C - φ. -/
theorem VagueAlong.weak (v : VagueAlong μ Y k f) (hf : Integrable f μ)
    (mass : (∫ x, f x ∂μ) = 1) (φ : X → ℝ) (hc : Continuous φ)
    {C : ℝ} (h : ∀ x, |φ x| ≤ C) :
    Tendsto (fun n => empirical Y (k n) φ) atTop (𝓝 (∫ x, φ x * f x ∂μ)) := by
  have hi : Integrable (fun x => φ x * f x) μ :=
    hf.bdd_mul hc.aestronglyMeasurable
      (ae_of_all μ (fun x => by simpa only [Real.norm_eq_abs] using h x))
  rw [tendsto_order]
  constructor
  · intro a ha
    have bd (x : X) : 0 ≤ C + φ x ∧ C + φ x ≤ 2 * C := by
      have hh := abs_le.mp (h x)
      constructor <;> linarith
    have low : C + a < ∫ x, (C + φ x) * f x ∂μ := by
      simp only [add_mul]
      rw [integral_add (hf.const_mul C) hi, integral_const_mul, mass, mul_one]
      exact add_lt_add_right ha _
    filter_upwards [v.lower hf (fun x => C + φ x) (continuous_const.add hc) bd _ low] with n hn
    rw [(empirical_shift Y _ C φ).1] at hn
    linarith
  · intro a ha
    have bd (x : X) : 0 ≤ C - φ x ∧ C - φ x ≤ 2 * C := by
      have hh := abs_le.mp (h x)
      constructor <;> linarith
    have low : C - a < ∫ x, (C - φ x) * f x ∂μ := by
      simp only [sub_mul]
      rw [integral_sub (hf.const_mul C) hi, integral_const_mul, mass, mul_one]
      linarith
    filter_upwards [v.lower hf (fun x => C - φ x) (continuous_const.sub hc) bd _ low] with n hn
    rw [(empirical_shift Y _ C φ).2] at hn
    linarith

/-- Rigidity from the limiting power inequality. The input for each
subsequence consists of further vague convergence, an admissible density
and saturation of the limiting power inequality. Neither weak convergence
nor absence of mass loss is assumed. -/
theorem rigidity (T : Threshold μ W ν τ)
    (limits : ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (t : ℕ → ℕ) (g : X → ℝ), StrictMono t ∧ VagueAlong μ Y (s ∘ t) g ∧
        Admissible μ ν g ∧
        (∫ x, W x * filled W ν τ x ∂μ) ≤ ∫ x, W x * g x ∂μ)
    (φ : X → ℝ) (hc : Continuous φ) {C : ℝ} (h : ∀ x, |φ x| ≤ C) :
    Tendsto (fun n => empirical Y n φ) atTop (𝓝 (∫ x, φ x * filled W ν τ x ∂μ)) := by
  apply tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨u, _, ku⟩ := strictMono_subseq_of_tendsto_atTop hk
  obtain ⟨t, g, _, v, A, sat⟩ := limits (k ∘ u) ku
  have eq := (equality_iff T A).mp sat
  have v' : VagueAlong μ Y ((k ∘ u) ∘ t) (filled W ν τ) := by
    intro ψ cont support
    have he : (∫ x, ψ x * filled W ν τ x ∂μ) = ∫ x, ψ x * g x ∂μ := by
      apply integral_congr_ae
      filter_upwards [eq] with x hx
      simp only [hx]
    rw [he]
    exact v ψ cont support
  exact ⟨u ∘ t, v'.weak T.integrable T.unit_mass φ hc h⟩

end Convergence

#print axioms bathtub
#print axioms equality_iff
#print axioms rigidity

end
end Beamforming.Rigidity