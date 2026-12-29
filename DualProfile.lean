import Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The angular dual optimization in the lower-bound proof of Theorem 1.
At a tie the test splits its amplitude equally over the two antipodes.
This gives the same pairwise power envelope and pairing as an exclusive
tie-break rule, and allows a direct measurable construction. -/

open MeasureTheory Filter Topology
open scoped ComplexConjugate

noncomputable section
namespace Beamforming.Profile

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {A : Ω → Ω} {d : Ω → ℂ} {m p : ℝ}

/-- Exponent conjugate to exponent m. -/
def dualExp (m : ℝ) := 2 * m / (m - 1)

lemma dual_pos (hm : 1 < m) : 0 < dualExp m := by
  have h0 : 0 < m := by linarith
  exact div_pos (by positivity) (by linarith)

lemma exponent_gt_one (hm : 1 < m) : 1 < exponent m := by
  have h0 : 0 < m+1 := by linarith
  exact (lt_div_iff₀ h0).mpr (by linarith)

lemma exp_relation (hm : 1 < m) : (exponent m - 1) * dualExp m = exponent m := by
  have h0 : 0 < m-1 := by linarith
  have h1 : 0 < m+1 := by linarith
  unfold exponent dualExp
  field_simp
  ring

def share (x y : ℝ) : ℝ := if y < x then 1 else if x < y then 0 else 1/2

lemma share_nn (x y : ℝ) : 0 ≤ share x y := by
  unfold share
  split_ifs <;> norm_num

lemma share_pair {x y : ℝ} (p : ℝ) :
    share x y * x ^ p + share y x * y ^ p = max x y ^ p := by
  rcases lt_trichotomy x y with h|h|h
  · simp [share, h, not_lt.mpr h.le, max_eq_right h.le]
  · subst y
    simp [share]
    ring
  · simp [share, h, not_lt.mpr h.le, max_eq_left h.le]

def aligned (p : ℝ) (z : ℂ) : ℂ :=
  ((‖z‖ ^ (p-1) : ℝ) : ℂ) * (z / (‖z‖ : ℂ))

lemma aligned_norm (hp : 1 < p) (z : ℂ) : ‖aligned p z‖ = ‖z‖ ^ (p-1) := by
  by_cases hz : z = 0
  · simp [aligned, hz, Real.zero_rpow (sub_pos.mpr hp).ne']
  rw [aligned, norm_mul, norm_div, Complex.norm_real ‖z‖, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz), mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

lemma aligned_pair (hp : 1 < p) (z : ℂ) :
    conj (aligned p z) * z = ((‖z‖ ^ p : ℝ) : ℂ) := by
  by_cases hz : z = 0
  · simp [hz, Real.zero_rpow (by linarith : p ≠ 0)]
  have hn := norm_pos_iff.mpr hz
  have hc := Complex.ofReal_ne_zero.mpr hn.ne'
  have hpwr : ‖z‖ ^ p = ‖z‖ ^ (p-1) * ‖z‖ := by
    rw [Real.rpow_sub hn p 1, Real.rpow_one, div_mul_cancel₀ _ hn.ne']
  rw [aligned, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal, mul_assoc,
    div_mul_eq_mul_div, Complex.conj_mul', hpwr, Complex.ofReal_mul]
  field_simp

def selector (p : ℝ) (z w : ℂ) : ℂ :=
  (share ‖z‖ ‖w‖ : ℂ) * aligned p z

lemma selector_norm (hp : 1 < p) (z w : ℂ) :
    ‖selector p z w‖ = share ‖z‖ ‖w‖ * ‖z‖ ^ (p - 1) := by
  rw [selector, norm_mul, Complex.norm_real, Real.norm_of_nonneg (share_nn _ _), aligned_norm hp]

lemma selector_pair (hp : 1 < p) (z w : ℂ) :
    conj (selector p z w) * z = ((share ‖z‖ ‖w‖ * ‖z‖ ^ p : ℝ) : ℂ) := by
  rw [selector, map_mul, Complex.conj_ofReal, mul_assoc, aligned_pair hp, Complex.ofReal_mul]

def dualTest (m : ℝ) (A : Ω → Ω) (d : Ω → ℂ) (u : Ω) : ℂ :=
  selector (exponent m) (d u) (d (A u))

def envelope (A : Ω → Ω) (z : Ω → ℂ) (u : Ω) : ℝ := ‖z u‖ + ‖z (A u)‖

omit [MeasurableSpace Ω] in
lemma envelope_eq (hm : 1 < m) (hA : Function.Involutive A) (u : Ω) :
    envelope A (dualTest m A d) u = peak A d u ^ (exponent m - 1) := by
  unfold envelope dualTest peak
  rw [hA u, selector_norm (exponent_gt_one hm), selector_norm (exponent_gt_one hm),
    share_pair]

omit [MeasurableSpace Ω] in
lemma envelope_moment (hm : 1 < m) (hA : Function.Involutive A) (u : Ω) :
    envelope A (dualTest m A d) u ^ dualExp m = peak A d u ^ exponent m := by
  rw [envelope_eq hm hA, ← Real.rpow_mul (peak_nn A d u), exp_relation hm]

lemma share_meas (hd : MemLp d 2 μ) (hA : MeasurePreserving A μ μ) :
    AEMeasurable (fun u => share ‖d u‖ ‖d (A u)‖) μ := by
  have hs : Measurable (fun x : ℝ × ℝ => share x.1 x.2) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst) measurable_const
      (Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
        measurable_const)
  exact hs.comp_aemeasurable (hd.1.norm.aemeasurable.prodMk
    (hd.1.comp_measurePreserving hA).norm.aemeasurable)

lemma dual_meas (hd : MemLp d 2 μ) (hA : MeasurePreserving A μ μ) :
    AEMeasurable (dualTest m A d) μ := by
  have hn := hd.1.norm.aemeasurable
  exact (share_meas hd hA).complex_ofReal.mul
    ((hn.pow_const (exponent m-1)).complex_ofReal.mul (hd.1.aemeasurable.div hn.complex_ofReal))

variable [IsFiniteMeasure μ]

/-- The maximizing test is admissible in the extended limit-dual inequality. -/
theorem dual_mem (hm : 1 < m) (hd : MemLp d 2 μ) (hA : MeasurePreserving A μ μ)
    (hi : Function.Involutive A) :
    MemLp (dualTest m A d) (ENNReal.ofReal (dualExp m)) μ := by
  have hm0 : 0 < m := by linarith
  have hp := dual_pos hm
  have hme := dual_meas (m := m) hd hA
  apply (integrable_norm_rpow_iff hme.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hp.le]
  refine (profile_int hd hA hm0).1.mono_nonneg
    (hme.norm.pow_const _).aestronglyMeasurable
    (ae_of_all μ fun x => Real.rpow_nonneg (norm_nonneg _) _) ?_
  refine ae_of_all μ fun u => ?_
  rw [← envelope_moment hm hi]
  exact Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)) hp.le

/-- The test-target pairing is exactly half of the peak p-moment. -/
theorem dual_pairing (hm : 1 < m) (hd : MemLp d 2 μ) (hA : MeasurePreserving A μ μ)
    (hi : Function.Involutive A) :
    ‖∫ u, conj (dualTest m A d u) * d u ∂μ‖ = (∫ u, peak A d u ^ exponent m ∂μ) / 2 := by
  let a := fun u => share ‖d u‖ ‖d (A u)‖ * ‖d u‖ ^ exponent m
  have ha (u : Ω) : 0 ≤ a u := mul_nonneg (share_nn _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hap (u : Ω) : a u + a (A u) = peak A d u ^ exponent m := by
    unfold a peak
    rw [hi u, share_pair]
  have hai : Integrable a μ := by
    refine (profile_int hd hA (show 0 < m by linarith)).1.mono_nonneg
      ((share_meas hd hA).mul (hd.1.norm.aemeasurable.pow_const _)).aestronglyMeasurable
      (ae_of_all μ ha) ?_
    exact ae_of_all μ fun u => (le_add_of_nonneg_right (ha (A u))).trans_eq (hap u)
  have haAi : Integrable (fun u => a (A u)) μ := (hA.integrable_comp hai.1).mpr hai
  have hs : (∫ u, a (A u) ∂μ) = ∫ u, a u ∂μ := by
    have h := integral_map hA.measurable.aemeasurable (f := a) (by rw [hA.map_eq]; exact hai.1)
    rw [hA.map_eq] at h
    exact h.symm
  have heq (u : Ω) : conj (dualTest m A d u) * d u = (a u : ℂ) :=
    selector_pair (exponent_gt_one hm) _ _
  have hnon : 0 ≤ ∫ x, a x ∂μ := integral_nonneg ha
  simp_rw [heq, ← hap]
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg hnon,
    integral_add hai haAi, hs]
  ring

/-- Dimensional constants used in the continuous reference calculation. -/
def coefficient (m V a β : ℝ) : ℝ := V ^ (1/m) / (2 * a * β ^ (1-1/m))

/-- Product of the spatial prefactors from the limit dual and density estimates. -/
def spatial (m V a β δ : ℝ) : ℝ :=
  a * δ ^ (m-1) / (m * V) * (m * (β * δ ^ (-m) * V) ^ (1-1/m))

lemma normalization {V a β δ : ℝ} (hm : 0 < m) (hV : 0 < V) (ha : 0 < a)
    (hβ : 0 < β) (hδ : 0 < δ) :
    2 * coefficient m V a β * spatial m V a β δ = 1 := by
  have hV1 : V ^ (1/m) * V ^ (1-1/m) = V := by
    rw [← Real.rpow_add hV, show 1/m + (1-1/m) = 1 by ring, Real.rpow_one]
  have hd1 : δ ^ (m-1) * (δ ^ (-m)) ^ (1-1/m) = 1 := by
    rw [← Real.rpow_mul hδ.le, ← Real.rpow_add hδ,
      show m-1 + -m * (1-1/m) = 0 by field_simp; ring, Real.rpow_zero]
  have hbn := (Real.rpow_pos_of_pos hβ (1-1/m)).ne'
  unfold coefficient spatial
  rw [Real.mul_rpow (by positivity : 0 ≤ β * δ ^ (-m)) hV.le,
    Real.mul_rpow hβ.le (Real.rpow_nonneg hδ.le _)]
  field_simp
  rw [show (m-1)/m = 1-1/m by field_simp]
  linear_combination V ^ (1/m) * V ^ (1-1/m) * hd1 + hV1

lemma dual_scalar {I C L : ℝ} (hm : 1 < m) (hI : 0 ≤ I) (hL : 0 ≤ L)
    (h : 2 * C * (I / 2) ^ 2 ≤ L * I ^ (2 / dualExp m)) :
    C / 2 * I ^ (2 / exponent m) ≤ L := by
  have hm0 : 0 < m := by linarith
  have hp := exponent_pos hm0
  rcases hI.eq_or_lt with hI|hI
  · rw [← hI, Real.zero_rpow (by positivity), mul_zero]
    exact hL
  have he : 2 / exponent m + 2 / dualExp m = 2 := by
    have h1 : 0 < m+1 := by linarith
    have h2 : 0 < m-1 := by linarith
    unfold exponent dualExp
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hI (2 / dualExp m))
  rw [mul_assoc, ← Real.rpow_add hI, he, Real.rpow_two]
  linarith

/-- Angular optimization after the limit-dual and density estimates.
These two estimates are combined in the hypothesis H, with their actual
normalizations. There is no assumption identifying an optimal test. -/
theorem dual_lower (hm : 1 < m) (hd : MemLp d 2 μ) (hA : MeasurePreserving A μ μ)
    (hi : Function.Involutive A)
    {V a β δ L : ℝ} (hV : 0 < V) (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (hL : 0 ≤ L)
    (H : ∀ z : Ω → ℂ, MemLp z (ENNReal.ofReal (dualExp m)) μ →
      ‖∫ u, conj (z u) * d u ∂μ‖ ^ 2 ≤
        L * spatial m V a β δ * lpSq μ (dualExp m) (envelope A z)) :
    lower μ A d m (coefficient m V a β) ≤ L := by
  have h := H _ (dual_mem hm hd hA hi)
  rw [dual_pairing hm hd hA hi] at h
  unfold lpSq at h
  simp_rw [envelope_moment hm hi] at h
  have hC : 0 < coefficient m V a β := by unfold coefficient; positivity
  have hI : 0 ≤ ∫ u, peak A d u ^ exponent m ∂μ :=
    integral_nonneg fun u => Real.rpow_nonneg (peak_nn A d u) _
  apply dual_scalar hm hI hL
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * coefficient m V a β)).trans_eq ?_
  rw [← mul_assoc, mul_left_comm _ L, normalization (by linarith) hV ha hβ hδ, mul_one]

end Beamforming.Profile
