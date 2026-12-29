import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter Topology
noncomputable section
namespace Beamforming.Profile
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/- Analytic coefficient statements for Section III. The angular domain need
only carry a finite measure with a measure-preserving transformation A.
For the paper A is the antipodal map. All exponents in the code are real. -/

/-- Hölder exponent used for angular profiles, for a real dimension m > 0. -/
def exponent (m : ℝ) : ℝ := 2 * m / (m + 1)

/-- Square of the L^p norm of a nonnegative magnitude function. -/
def lpSq (μ : Measure Ω) (p : ℝ) (b : Ω → ℝ) : ℝ :=
  (∫ u, b u ^ p ∂μ) ^ (2 / p)

def peak (A : Ω → Ω) (d : Ω → ℂ) (u : Ω) : ℝ := max ‖d u‖ ‖d (A u)‖

def rms (A : Ω → Ω) (d : Ω → ℂ) (u : Ω) : ℝ :=
  Real.sqrt ((‖d u‖ ^ 2 + ‖d (A u)‖ ^ 2) / 2)

def lower (μ : Measure Ω) (A : Ω → Ω) (d : Ω → ℂ) (m C : ℝ) : ℝ :=
  (C / 2) * lpSq μ (exponent m) (peak A d)

def upper (μ : Measure Ω) (A : Ω → Ω) (d : Ω → ℂ) (m C : ℝ) : ℝ :=
  C * lpSq μ (exponent m) (rms A d)

def exactValue (μ : Measure Ω) (d : Ω → ℂ) (m C : ℝ) : ℝ :=
  2 ^ (1 / m) * C * lpSq μ (exponent m) (fun u => ‖d u‖)

variable {A : Ω → Ω} {d : Ω → ℂ} {m p : ℝ}

lemma exponent_pos (hm : 0 < m) : 0 < exponent m := by
  unfold exponent
  positivity

lemma exponent_two_div (hm : 0 < m) : 2 / exponent m = 1 + 1 / m := by
  unfold exponent
  field_simp

omit [MeasurableSpace Ω] in
lemma peak_nn (A : Ω → Ω) (d : Ω → ℂ) (u : Ω) : 0 ≤ peak A d u :=
  (norm_nonneg _).trans (le_max_left _ _)

omit [MeasurableSpace Ω] in
lemma rms_nn (A : Ω → Ω) (d : Ω → ℂ) (u : Ω) : 0 ≤ rms A d u :=
  Real.sqrt_nonneg _

omit [MeasurableSpace Ω] in
lemma peak_rms (A : Ω → Ω) (d : Ω → ℂ) (u : Ω) :
    peak A d u ≤ Real.sqrt 2 * rms A d u ∧ rms A d u ≤ peak A d u := by
  have hx := norm_nonneg (d u)
  have hy := norm_nonneg (d (A u))
  have hsq : (rms A d u)^2 = (‖d u‖ ^ 2 + ‖d (A u)‖ ^ 2) / 2 :=
    Real.sq_sqrt (by positivity)
  have h0 := rms_nn A d u
  have h2 : (Real.sqrt 2 * rms A d u)^2 = ‖d u‖ ^ 2 + ‖d (A u)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), hsq]
    ring
  have hst : 0 ≤ Real.sqrt 2 * rms A d u := by positivity
  unfold peak
  rcases le_total ‖d u‖ ‖d (A u)‖ with h|h
  · rw [max_eq_right h]
    constructor <;> nlinarith [sq_nonneg ‖d u‖, pow_le_pow_left₀ hx h 2]
  · rw [max_eq_left h]
    constructor <;> nlinarith [sq_nonneg ‖d (A u)‖, pow_le_pow_left₀ hy h 2]

lemma lpSq_mono {f g : Ω → ℝ} (hp : 0 < p) (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x)
    (hfint : Integrable (fun x => f x ^ p) μ) (hgint : Integrable (fun x => g x ^ p) μ) :
    lpSq μ p f ≤ lpSq μ p g := by
  apply Real.rpow_le_rpow _ _ (show 0 ≤ 2 / p by positivity)
  · exact integral_nonneg fun x => Real.rpow_nonneg (hf x) _
  · exact integral_mono hfint hgint fun x => Real.rpow_le_rpow (hf x) (hfg x) hp.le

lemma lpSq_scale {f : Ω → ℝ} (μ : Measure Ω) (hp : 0 < p) (hf : ∀ u, 0 ≤ f u)
    {c : ℝ} (hc : 0 ≤ c) :
    lpSq μ p (fun u => c * f u) = c ^ 2 * lpSq μ p f := by
  unfold lpSq
  simp_rw [Real.mul_rpow hc (hf _) (z := p)]
  rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg hc _)
    (integral_nonneg (fun u => Real.rpow_nonneg (hf u) _)), ← Real.rpow_mul hc,
    show p * (2/p) = 2 by field_simp, Real.rpow_two]

variable [IsFiniteMeasure μ]

lemma target_int (hd : MemLp d 2 μ) (hm : 0 < m) :
    Integrable (fun x => ‖d x‖ ^ exponent m) μ := by
  refine integrable_norm_rpow_of_le hd.1 (exponent_pos hm).le
    (show (0 : ℝ) ≤ 2 by norm_num) ?_ ?_
  · exact (div_le_iff₀ (by positivity : 0 < m+1)).mpr (by linarith)
  · simpa using hd.integrable_norm_rpow'

lemma profile_int (hd : MemLp d 2 μ) (hA : MeasurePreserving A μ μ) (hm : 0 < m) :
    Integrable (fun x => peak A d x ^ exponent m) μ ∧
    Integrable (fun x => rms A d x ^ exponent m) μ := by
  have h0 := target_int hd hm
  have h1 : Integrable (fun u => ‖d (A u)‖ ^ exponent m) μ := (hA.integrable_comp h0.1).mpr h0
  have hf := hd.1.norm.aemeasurable
  have hg := (hd.1.comp_measurePreserving hA).norm.aemeasurable
  have hpeak : Integrable (fun x => peak A d x ^ exponent m) μ := by
    refine (h0.add h1).mono_nonneg ((hf.max hg).pow_const (exponent m)).aestronglyMeasurable
      (ae_of_all μ fun x => Real.rpow_nonneg (peak_nn _ _ _) _) ?_
    refine ae_of_all μ fun x => ?_
    change max ‖d x‖ ‖d (A x)‖ ^ exponent m ≤ ‖d x‖ ^ exponent m + ‖d (A x)‖ ^ exponent m
    rcases le_total ‖d x‖ ‖d (A x)‖ with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
  refine ⟨hpeak, hpeak.mono_nonneg ?_ (ae_of_all μ fun x => Real.rpow_nonneg (rms_nn _ _ _) _) ?_⟩
  · exact (((((hf.pow_const (2 : ℕ)).add (hg.pow_const (2 : ℕ))).div_const 2).sqrt).pow_const
      (exponent m)).aestronglyMeasurable
  · exact ae_of_all μ fun x => Real.rpow_le_rpow (rms_nn _ _ _) (peak_rms A d x).2
      (exponent_pos hm).le

/-- The actual lower and upper coefficients are ordered and within a factor two. -/
theorem factor_two (hd : MemLp d 2 μ) (hA : MeasurePreserving A μ μ) (hm : 0 < m)
    {C : ℝ} (hC : 0 ≤ C) :
    lower μ A d m C ≤ upper μ A d m C ∧ upper μ A d m C ≤ 2 * lower μ A d m C := by
  obtain ⟨hint, hr⟩ := profile_int hd hA hm
  have hp := exponent_pos hm
  have hsc : Integrable (fun x => (Real.sqrt 2 * rms A d x) ^ exponent m) μ := by
    simp_rw [Real.mul_rpow (Real.sqrt_nonneg 2) (rms_nn A d _) (z := exponent m)]
    exact hr.const_mul _
  have hlow := lpSq_mono hp (peak_nn A d) (fun x => (peak_rms A d x).1) hint hsc
  have hhi := lpSq_mono hp (rms_nn A d) (fun x => (peak_rms A d x).2) hr hint
  rw [lpSq_scale μ hp (rms_nn A d) (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)] at hlow
  unfold lower upper
  constructor
  · linarith [mul_le_mul_of_nonneg_left hlow hC]
  · linarith [mul_le_mul_of_nonneg_left hhi hC]

/-- One-sided support doubles the p-moment under the peak operation. -/
lemma peak_moment (hd : MemLp d 2 μ) (hA : MeasurePreserving A μ μ) (hm : 0 < m)
    (hos : ∀ᵐ u ∂μ, d u * d (A u) = 0) :
    (∫ u, peak A d u ^ exponent m ∂μ) = 2 * (∫ u, ‖d u‖ ^ exponent m ∂μ) := by
  have h0 := target_int hd hm
  have h1 : Integrable (fun u => ‖d (A u)‖ ^ exponent m) μ := (hA.integrable_comp h0.1).mpr h0
  have h2 : (∫ u, ‖d (A u)‖ ^ exponent m ∂μ) = ∫ u, ‖d u‖ ^ exponent m ∂μ := by
    have h := integral_map hA.measurable.aemeasurable
      (f := fun u => ‖d u‖ ^ exponent m) (by rw [hA.map_eq]; exact h0.1)
    rw [hA.map_eq] at h
    exact h.symm
  calc
    _ = ∫ u, (‖d u‖ ^ exponent m + ‖d (A u)‖ ^ exponent m) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hos] with u hu
      rcases mul_eq_zero.mp hu with hu|hu
      · simp [peak, hu, Real.zero_rpow (exponent_pos hm).ne']
      · simp [peak, hu, Real.zero_rpow (exponent_pos hm).ne']
    _ = _ := by
      rw [integral_add h0 h1]
      change (∫ u, ‖d u‖ ^ exponent m ∂μ) + (∫ u, ‖d (A u)‖ ^ exponent m ∂μ) = _
      rw [h2, two_mul]

/-- Exact coincidence of both coefficients for a one-sided target. -/
theorem one_sided (hd : MemLp d 2 μ) (hA : MeasurePreserving A μ μ) (hm : 0 < m)
    (hos : ∀ᵐ u ∂μ, d u * d (A u) = 0) (C : ℝ) :
    lower μ A d m C = exactValue μ d m C ∧ upper μ A d m C = exactValue μ d m C := by
  have hlow : lower μ A d m C = exactValue μ d m C := by
    have hnn : 0 ≤ ∫ u, ‖d u‖ ^ exponent m ∂μ :=
      integral_nonneg (fun u => by positivity)
    unfold lower exactValue lpSq
    rw [peak_moment hd hA hm hos, Real.mul_rpow (by norm_num) hnn, exponent_two_div hm,
      Real.rpow_add (by norm_num : (0:ℝ)<2) 1, Real.rpow_one]
    ring
  have heq : lpSq μ (exponent m) (peak A d) =
      lpSq μ (exponent m) (fun u => Real.sqrt 2 * rms A d u) := by
    unfold lpSq
    congr 1
    apply integral_congr_ae
    filter_upwards [hos] with u hu
    have h : peak A d u = Real.sqrt 2 * rms A d u := by
      have hsq : (Real.sqrt 2 * rms A d u)^2 = ‖d u‖ ^ 2 + ‖d (A u)‖ ^ 2 := by
        unfold rms
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
        ring
      have h0 := peak_nn A d u
      have h1 := rms_nn A d u
      have h2 : 0 ≤ Real.sqrt 2 * rms A d u := by positivity
      have h3 : (peak A d u)^2 = ‖d u‖ ^ 2 + ‖d (A u)‖ ^ 2 := by
        rcases mul_eq_zero.mp hu with hu|hu <;> simp [peak, hu]
      nlinarith
    rw [h]
  rw [lpSq_scale μ (exponent_pos hm) (rms_nn A d) (Real.sqrt_nonneg 2),
    Real.sq_sqrt (by norm_num)] at heq
  refine ⟨hlow, ?_⟩
  rw [← hlow]
  unfold upper lower
  rw [heq]
  ring

/-- The convergence step of Theorem 1, conditional on the asymptotic bounds.
The bounds are inputs here. Boundedness is explicit because the Lean real
limsup and liminf use conditionally complete orders. -/
theorem one_sided_limit (hd : MemLp d 2 μ) (hA : MeasurePreserving A μ μ) (hm : 0 < m)
    (hos : ∀ᵐ u ∂μ, d u * d (A u) = 0) {C : ℝ} {s : ℕ → ℝ}
    (hbelow : atTop.IsBoundedUnder (· ≥ ·) s) (habove : atTop.IsBoundedUnder (· ≤ ·) s)
    (hlo : lower μ A d m C ≤ liminf s atTop)
    (hhi : limsup s atTop ≤ upper μ A d m C) :
    Tendsto s atTop (𝓝 (exactValue μ d m C)) := by
  obtain ⟨h1,h2⟩ := one_sided hd hA hm hos C
  rw [h1] at hlo
  rw [h2] at hhi
  exact tendsto_of_le_liminf_of_limsup_le hlo hhi habove hbelow


section Variational
omit [IsFiniteMeasure μ]

lemma root_memLp {f : Ω → ℝ} (hp : 0 < p)
    (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    MemLp (fun x => f x ^ (1/p)) (ENNReal.ofReal p) μ := by
  have h0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hmeas := (hf.1.aemeasurable.pow_const (1/p)).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hmeas h0 ENNReal.ofReal_ne_top).mp
  simp_rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (Real.rpow_nonneg (hn _) _),
    one_div, Real.rpow_inv_rpow (hn _) hp.ne']
  exact hf

/-- Integral form of Hölder in terms of two nonnegative L¹ functions. -/
lemma geometric_mean {f g : Ω → ℝ} {q : ℝ}
    (hpq : p.HolderConjugate q)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    (∫ u, f u ^ (1/p) * g u ^ (1/q) ∂μ) ≤
      (∫ u, f u ∂μ) ^ (1/p) * (∫ u, g u ∂μ) ^ (1/q) := by
  have hf' := root_memLp hpq.pos hf hf0
  have hg' := root_memLp hpq.symm.pos hg hg0
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all μ fun x => Real.rpow_nonneg (hf0 x) _) (ae_of_all μ fun x =>
      Real.rpow_nonneg (hg0 x) _) hf' hg'
  simp_rw [one_div, Real.rpow_inv_rpow (hf0 _) hpq.pos.ne',
    Real.rpow_inv_rpow (hg0 _) hpq.symm.pos.ne'] at h
  simpa only [one_div] using h

/-- The radial coefficient before multiplication by the dimensional constant. -/
def radial (μ : Measure Ω) (m : ℝ) (b ρ : Ω → ℝ) : ℝ :=
  (∫ u, ρ u ^ m ∂μ) ^ (1/m) * (∫ u, b u ^ 2 / ρ u ∂μ)

/-- The formal profile supplied by equality in Hölder. -/
def optimal (m : ℝ) (b : Ω → ℝ) (u : Ω) : ℝ := b u ^ (2/(m+1))

/-- Radial variational bound, directly from Hölder with conjugate
exponents m+1 and (m+1)/m. -/
theorem holder_bound (hm : 0 < m) {b ρ : Ω → ℝ}
    (hb : ∀ u, 0 ≤ b u) (hρ : ∀ u, 0 < ρ u)
    (hvol : Integrable (fun u => ρ u ^ m) μ)
    (hpen : Integrable (fun u => b u ^ 2 / ρ u) μ) :
    lpSq μ (exponent m) b ≤ radial μ m b ρ := by
  have hc : Real.HolderConjugate (m + 1) ((m + 1) / m) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by linarith, ?_⟩
    field_simp
    ring
  have hf : ∀ u, 0 ≤ ρ u ^ m := fun u => Real.rpow_nonneg (hρ u).le _
  have hg : ∀ u, 0 ≤ b u ^ 2 / ρ u := fun u => div_nonneg (sq_nonneg _) (hρ u).le
  have h := geometric_mean hc hvol hpen hf hg
  have he : 1 / ((m+1)/m) = m/(m+1) := by field_simp
  have hid : ∀ u, (ρ u ^ m) ^ (1 / (m+1)) * (b u ^ 2 / ρ u) ^ (m / (m+1)) =
      b u ^ exponent m := by
    intro u
    rw [← Real.rpow_mul (hρ u).le, Real.div_rpow (sq_nonneg _) (hρ u).le,
      show m * (1/(m+1)) = m/(m+1) by ring,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hρ u) _).ne',
      ← Real.rpow_two, ← Real.rpow_mul (hb u)]
    unfold exponent
    ring_nf
  simp_rw [he, hid] at h
  have hF : 0 ≤ ∫ u, ρ u ^ m ∂μ := integral_nonneg hf
  have hG : 0 ≤ ∫ u, b u ^ 2 / ρ u ∂μ := integral_nonneg hg
  have hI : 0 ≤ ∫ u, b u ^ exponent m ∂μ := integral_nonneg (fun u => Real.rpow_nonneg (hb u) _)
  have hp := exponent_pos hm
  have hpow := Real.rpow_le_rpow hI h (show 0 ≤ 2 / exponent m by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hF _) (Real.rpow_nonneg hG _), ← Real.rpow_mul hF,
    ← Real.rpow_mul hG, exponent_two_div hm, show 1/(m+1)*(1+1/m) = 1/m by field_simp,
    show m/(m+1)*(1+1/m) = 1 by field_simp, Real.rpow_one] at hpow
  unfold lpSq radial
  rw [exponent_two_div hm]
  exact hpow

omit [MeasurableSpace Ω] in
lemma optimal_moment (hm : 0 < m) {b : Ω → ℝ} (hb : ∀ u, 0 ≤ b u) (u : Ω) :
    optimal m b u ^ m = b u ^ exponent m ∧ b u ^ 2 / optimal m b u = b u ^ exponent m := by
  unfold optimal
  constructor
  · rw [← Real.rpow_mul (hb u), show 2 / (m+1) * m = exponent m by unfold exponent; ring]
  · rcases (hb u).eq_or_lt with h|h
    · rw [← h, Real.zero_rpow (exponent_pos hm).ne']
      simp
    · rw [← Real.rpow_two, ← Real.rpow_sub h,
        show 2 - 2/(m+1) = exponent m by unfold exponent; field_simp; ring]

/-- Equality at the formal profile, with the removable quotient assigned zero
where b vanishes. Strictly positive bounded approximations are handled separately. -/
theorem optimal_value (hm : 0 < m) {b : Ω → ℝ} (hb : ∀ u, 0 ≤ b u) :
    radial μ m b (optimal m b) = lpSq μ (exponent m) b := by
  have hI : 0 ≤ ∫ u, b u ^ exponent m ∂μ := integral_nonneg (fun u => Real.rpow_nonneg (hb u) _)
  unfold radial lpSq
  simp_rw [(optimal_moment hm hb _).1, (optimal_moment hm hb _).2]
  rw [exponent_two_div hm, Real.rpow_add_of_nonneg hI (by norm_num) (by positivity),
    Real.rpow_one, mul_comm]
end Variational

/-- The truncated positive profile is admissible for any cut M ≥ 1. -/
def clipped (m : ℝ) (b : Ω → ℝ) (M : ℝ) (u : Ω) : ℝ :=
  max M⁻¹ (min M (optimal m b u))

variable {b : Ω → ℝ} {M : ℝ}

omit [MeasurableSpace Ω] in
lemma clipped_range (hM : 1 ≤ M) (m : ℝ) (b : Ω → ℝ) (u : Ω) :
    M⁻¹ ≤ clipped m b M u ∧ clipped m b M u ≤ M ∧ 0 < clipped m b M u := by
  have hM0 : 0 < M := by linarith
  exact ⟨le_max_left _ _, max_le ((inv_le_one_of_one_le₀ hM).trans hM) (min_le_left _ _),
    (inv_pos.mpr hM0).trans_le (le_max_left _ _)⟩

omit [MeasurableSpace Ω] in
lemma clipped_bounds (hm : 0 < m) (hb : ∀ x, 0 ≤ b x) (hM : 1 ≤ M) (u : Ω) :
    ‖clipped m b M u ^ m‖ ≤ b u ^ exponent m + 1 ∧
    ‖b u ^ 2 / clipped m b M u‖ ≤ b u ^ exponent m + b u ^ 2 := by
  have hr := (clipped_range hM m b u).2.2
  have hM0 : 0 < M := by linarith
  have h0 := hb u
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.le _),
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hr.le)]
  constructor
  · by_cases h : min M (optimal m b u) ≤ M⁻¹
    · rw [clipped, max_eq_left h]
      exact (Real.rpow_le_one (by positivity) (inv_le_one_of_one_le₀ hM) hm.le).trans
        (le_add_of_nonneg_left (by positivity))
    · have hr' : clipped m b M u ≤ optimal m b u := by
        rw [clipped, max_eq_right (le_of_not_ge h)]
        exact min_le_right _ _
      exact (Real.rpow_le_rpow hr.le hr' hm.le).trans
        ((optimal_moment hm hb u).1.le.trans (le_add_of_nonneg_right (by norm_num)))
  · by_cases h : optimal m b u ≤ M
    · by_cases h' : b u = 0
      · rw [h', Real.zero_rpow (exponent_pos hm).ne']
        simp
      have hv : 0 < optimal m b u := Real.rpow_pos_of_pos (lt_of_le_of_ne h0 (Ne.symm h')) _
      have hr' : optimal m b u ≤ clipped m b M u := by
        rw [clipped, min_eq_right h]
        exact le_max_right _ _
      exact (div_le_div_of_nonneg_left (sq_nonneg _) hv hr').trans
        ((optimal_moment hm hb u).2.le.trans (le_add_of_nonneg_right (sq_nonneg _)))
    · have hr' : 1 ≤ clipped m b M u := by
        rw [clipped, min_eq_left (le_of_not_ge h)]
        exact hM.trans (le_max_right _ _)
      exact (div_le_self (sq_nonneg _) hr').trans (le_add_of_nonneg_left (by positivity))

omit [MeasurableSpace Ω] in
lemma clipped_pointwise (hm : 0 < m) (hb : ∀ x, 0 ≤ b x) (u : Ω) :
    Tendsto (fun M => clipped m b M u ^ m) atTop (𝓝 (b u ^ exponent m)) ∧
    Tendsto (fun M => b u ^ 2 / clipped m b M u) atTop (𝓝 (b u ^ exponent m)) := by
  rcases (hb u).eq_or_lt with h|h
  · have ho : optimal m b u = 0 := by
      rw [optimal, ← h, Real.zero_rpow (by positivity)]
    rw [← h, Real.zero_rpow (exponent_pos hm).ne']
    constructor
    · have hlim := (tendsto_inv_atTop_zero (𝕜 := ℝ)).rpow_const (Or.inr hm.le)
      rw [Real.zero_rpow hm.ne'] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (1:ℝ)] with M hM
      have hM0 : 0 ≤ M := by linarith
      rw [clipped, ho, min_eq_right hM0, max_eq_left (inv_nonneg.mpr hM0)]
    · simp
  · have ht : 0 < optimal m b u := Real.rpow_pos_of_pos h _
    have hclip : ∀ᶠ M in atTop, clipped m b M u = optimal m b u := by
      filter_upwards [eventually_ge_atTop (optimal m b u),
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually (gt_mem_nhds ht)] with M hM hi
      exact (congrArg (max M⁻¹) (min_eq_right hM)).trans (max_eq_right hi.le)
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hclip] with M hM
      rw [hM, (optimal_moment hm hb u).1]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hclip] with M hM
      rw [hM, (optimal_moment hm hb u).2]

/-- Truncation recovers the optimum even when b vanishes or is unbounded.
No smooth approximation or lattice asymptotic is assumed here. -/
theorem clipped_limit (hm : 0 < m) (hb : ∀ x, 0 ≤ b x) (hb2 : Integrable (fun x => b x ^ 2) μ)
    (hbmeas : AEMeasurable b μ) (hbp : Integrable (fun x => b x ^ exponent m) μ) :
    Tendsto (fun M => radial μ m b (clipped m b M)) atTop (𝓝 (lpSq μ (exponent m) b)) := by
  have hc (M : ℝ) : AEMeasurable (clipped m b M) μ :=
    aemeasurable_const.max (aemeasurable_const.min (hbmeas.pow_const _))
  have h1 : Tendsto (fun M => ∫ u, clipped m b M u ^ m ∂μ) atTop
      (𝓝 (∫ u, b u ^ exponent m ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => b u ^ exponent m + 1)
      (Eventually.of_forall fun M => ((hc M).pow_const m).aestronglyMeasurable) ?_
      (hbp.add (integrable_const (1:ℝ))) (ae_of_all μ fun u => (clipped_pointwise hm hb u).1)
    exact (eventually_ge_atTop (1:ℝ)).mono fun M hM =>
      ae_of_all μ fun x => (clipped_bounds hm hb hM x).1
  have h2 : Tendsto (fun M => ∫ u, b u ^ 2 / clipped m b M u ∂μ) atTop
      (𝓝 (∫ u, b u ^ exponent m ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => b u ^ exponent m + b u ^ 2)
      (Eventually.of_forall fun M => (hb2.1.aemeasurable.div (hc M)).aestronglyMeasurable) ?_
      (hbp.add hb2) (ae_of_all μ fun u => (clipped_pointwise hm hb u).2)
    exact (eventually_ge_atTop (1:ℝ)).mono fun M hM =>
      ae_of_all μ fun x => (clipped_bounds hm hb hM x).2
  have hI : 0 ≤ ∫ u, b u ^ exponent m ∂μ := integral_nonneg (fun u => Real.rpow_nonneg (hb u) _)
  unfold lpSq
  rw [exponent_two_div hm, Real.rpow_add_of_nonneg hI (by norm_num) (by positivity),
    Real.rpow_one, mul_comm]
  exact (h1.rpow_const (Or.inr (by positivity : 0 ≤ 1 / m))).mul h2

/-- The admissible radial objectives, excluding the dimension constant C_m.
The class here consists of bounded measurable profiles bounded away from zero.
There is no smoothness requirement. -/
def values (μ : Measure Ω) (m : ℝ) (b : Ω → ℝ) : Set ℝ :=
  {v | ∃ (M : ℝ) (ρ : Ω → ℝ), 1 ≤ M ∧ AEMeasurable ρ μ ∧
    (∀ x, M⁻¹ ≤ ρ x ∧ ρ x ≤ M) ∧ Integrable (fun u => ρ u ^ m) μ ∧
      Integrable (fun u => b u ^ 2 / ρ u) μ ∧ radial μ m b ρ = v}

/-- Exact infimum of the profile problem for the manuscript's RMS profile.
No positivity or boundedness of the target is imposed. -/
theorem profile_infimum (hd : MemLp d 2 μ) (hA : MeasurePreserving A μ μ) (hm : 0 < m) :
    IsGLB (values μ m (rms A d)) (lpSq μ (exponent m) (rms A d)) := by
  let b := rms A d
  have hb := rms_nn A d
  have hbp := (profile_int hd hA hm).2
  have hd2 : Integrable (fun x => ‖d x‖ ^ 2) μ := by
    simpa using hd.integrable_norm_rpow'
  have hA2 : Integrable (fun x => ‖d (A x)‖ ^ 2) μ := (hA.integrable_comp hd2.1).mpr hd2
  have hb2 : Integrable (fun x => b x ^ 2) μ := by
    exact ((hd2.add hA2).div_const (2:ℝ)).congr (ae_of_all μ fun x =>
      (Real.sq_sqrt (by positivity : 0 ≤ (‖d x‖ ^ 2 + ‖d (A x)‖ ^ 2)/2)).symm)
  have hbm : AEMeasurable b μ := ((hd2.1.aemeasurable.add hA2.1.aemeasurable).div_const 2).sqrt
  constructor
  · rintro v ⟨M,ρ,hM,_,hr,hvol,hpen,rfl⟩
    have hM0 : 0 < M := by linarith
    exact holder_bound hm hb (fun x => (inv_pos.mpr hM0).trans_le (hr x).1) hvol hpen
  · intro v hv
    refine ge_of_tendsto (clipped_limit hm hb hb2 hbm hbp) ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with M hM
    have hc : AEMeasurable (clipped m b M) μ :=
      aemeasurable_const.max (aemeasurable_const.min (hbm.pow_const _))
    apply hv
    refine ⟨M, clipped m b M, hM, hc, fun x =>
      ⟨(clipped_range hM m b x).1, (clipped_range hM m b x).2.1⟩, ?_, ?_, rfl⟩
    · exact (hbp.add (integrable_const (1:ℝ))).mono' (hc.pow_const _).aestronglyMeasurable
        (ae_of_all μ fun x => (clipped_bounds hm hb hM x).1)
    · exact (hbp.add hb2).mono' (hb2.1.aemeasurable.div hc).aestronglyMeasurable
        (ae_of_all μ fun x => (clipped_bounds hm hb hM x).2)

end Beamforming.Profile
