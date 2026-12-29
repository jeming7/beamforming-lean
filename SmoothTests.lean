import SmoothDensity
import SmoothLimits

/-!
# Polynomial tests suffice for the lower endpoint

The approximation of the angular dual test is in L^q, before testing
against any discrete layout. The limiting mass and pairing are computed
for the selected test using the polar identities. No point values of
rough angular representatives are used at array locations.
-/

open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ENNReal
open Beamforming.Profile Beamforming.Asymptotic
noncomputable section
namespace Beamforming.Polar

variable {m : ℕ} [NeZero m]

def polyField (f : polynomials m) : Fields m :=
  ContinuousMap.toLp 2 (directions m) ℂ f.val

def powerFactor (m : ℕ) (δ : ℝ) : ℝ :=
  spatial m (unitBall m) (waveConstant m) (packingConstant m) δ

def polyBound (δ : ℝ) (f : polynomials m) : ℝ :=
  powerFactor m δ * lpSq (directions m) (dualExp m) (envelope antipode f.val)

lemma two_le_dualExp {s : ℝ} (hs : 1 < s) :
    (2 : ℝ≥0∞) ≤ ENNReal.ofReal (dualExp s) := by
  have h : 2 ≤ dualExp s := by
    unfold dualExp
    rw [le_div_iff₀ (by linarith : 0 < s-1)]
    linarith
  simpa using ENNReal.ofReal_le_ofReal h

omit [NeZero m] in
lemma pair_power_identity (hm : m = 2 ∨ m = 3) {δ : ℝ} (hδ : 0 < δ) (d : Fields m) :
    powerFactor m δ * lpSq (directions m) (dualExp m)
      (envelope antipode (dualTest m antipode d)) = (m:ℝ) * selectedLevel δ d := by
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  obtain ⟨hv,_,hβ⟩ := constants_pos hm
  have hI : 0 ≤ moment m d := integral_nonneg fun u =>
    Real.rpow_nonneg (peak_nn _ _ _) _
  unfold lpSq
  simp_rw [envelope_moment hm' antipode_involutive]
  exact (cutoff_power hm' hv hβ hδ hI).symm

lemma poly_inL2 {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 ≤ q) (f : polynomials m) :
    inL2 hq (ContinuousMap.toLp q (directions m) ℂ f.val) = polyField f := by
  apply Lp.ext
  exact ((inL2_ae _ _).trans (ContinuousMap.coeFn_toLp _ _)).trans
    (ContinuousMap.coeFn_toLp _ _).symm

theorem polynomial_approximation (hm : m = 2 ∨ m = 3) {δ : ℝ} (hδ : 0 < δ) (d : Fields m) :
    ∃ f : ℕ → polynomials m,
      Tendsto (fun j => ‖⟪polyField (f j),d⟫_ℂ‖ ^ 2) atTop (𝓝 (pairingSq m d)) ∧
      Tendsto (fun j => polyBound δ (f j)) atTop (𝓝 ((m:ℝ) * selectedLevel δ d)) := by
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  let q := ENNReal.ofReal (dualExp m)
  have hq2 : 2 ≤ q := two_le_dualExp hm'
  have hq0 : q ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ≥0∞) < 2) hq2).ne'
  have hq : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqt : q.toReal = dualExp m := ENNReal.toReal_ofReal (dual_pos hm').le
  haveI : Fact (1 ≤ q) := ⟨le_trans (by norm_num : (1:ℝ≥0∞) ≤ 2) hq2⟩
  have hA : MeasurePreserving antipode (directions m) (directions m) :=
    antipode_preserving _
  let z := dualTest m antipode d
  have hz : MemLp z q (directions m) :=
    dual_mem hm' (Lp.memLp d) hA antipode_involutive
  let Z := hz.toLp z
  obtain ⟨f,hf⟩ := approx_polynomial hq Z
  let zf := fun j => ContinuousMap.toLp q (directions m) ℂ (f j).val
  change Tendsto zf atTop (𝓝 Z) at hf
  refine ⟨f,?_,?_⟩
  · have hf2 : Tendsto (fun j => inL2 hq2 (zf j)) atTop (𝓝 (inL2 hq2 Z)) :=
      ((inL2_continuous hq2).tendsto Z).comp hf
    have ht : Tendsto (fun j => ‖⟪inL2 hq2 (zf j),d⟫_ℂ‖ ^ 2) atTop
        (𝓝 (‖⟪inL2 hq2 Z,d⟫_ℂ‖ ^ 2)) := (hf2.inner tendsto_const_nhds).norm.pow 2
    have he := inL2_pairing hq2 d hz.coeFn_toLp
    change ⟪inL2 hq2 Z,d⟫_ℂ = _ at he
    rw [he] at ht
    simpa only [zf, poly_inL2] using ht
  · have ht : Tendsto (fun j => powerFactor m δ * ‖pairMagnitude hA (zf j)‖^2)
        atTop (𝓝 (powerFactor m δ * ‖pairMagnitude hA Z‖^2)) :=
      ((((pairMagnitude_continuous hA).tendsto Z).comp hf).norm.pow 2).const_mul _
    have he := pairMagnitude_sq hq0 hq hA hz.coeFn_toLp
    change ‖pairMagnitude hA Z‖^2 = _ at he
    rw [he, hqt, pair_power_identity hm hδ d] at ht
    refine ht.congr' (Eventually.of_forall fun j => ?_)
    have hf' : zf j =ᵐ[directions m] (f j).val := ContinuousMap.coeFn_toLp _ _
    rw [pairMagnitude_sq hq0 hq hA hf', hqt]
    rfl


/-- The physical level of a polynomial test, before multiplying by m. -/
def polyLevel (δ : ℝ) (f : polynomials m) : ℝ :=
  cutoff m (amplitude m (unitBall m) (waveConstant m) δ)
    (centerDensity m δ) (unitBall m)
    (∫ u, envelope antipode f.val u ^ dualExp m ∂directions m)

omit [NeZero m] in
lemma polyBound_eq (hm : m = 2 ∨ m = 3) {δ : ℝ} (hδ : 0 < δ) (f : polynomials m) :
    polyBound δ f = (m:ℝ) * polyLevel δ f := by
  have hm' : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  obtain ⟨hv,_,hβ⟩ := constants_pos hm
  have hi : 0 ≤ ∫ u, envelope antipode f.val u ^ dualExp m ∂directions m :=
    integral_nonneg fun u => Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _
  exact (cutoff_power hm' hv hβ hδ hi).symm

theorem polynomial_level_approximation (hm : m = 2 ∨ m = 3)
    {δ : ℝ} (hδ : 0 < δ) (d : Fields m) :
    ∃ f : ℕ → polynomials m,
      Tendsto (fun j => ‖⟪polyField (f j),d⟫_ℂ‖ ^ 2) atTop (𝓝 (pairingSq m d)) ∧
      Tendsto (fun j => polyLevel δ (f j)) atTop (𝓝 (selectedLevel δ d)) := by
  obtain ⟨f,hf,hB⟩ := polynomial_approximation hm hδ d
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have ht := hB.div_const (m:ℝ)
  simp only [polyBound_eq hm hδ, mul_div_cancel_left₀ _ hm0] at ht
  exact ⟨f,hf,ht⟩

variable {n : ℕ} {k δ χ : ℝ} {d : Fields (n+1)}

/-- A single fixed polynomial at a time. This is precisely the residual
array estimate, before angular optimization. -/
def PolynomialPower (n : ℕ) (k δ χ : ℝ) : Prop :=
  ∀ f : polynomials (n+1), polyField f ≠ 0 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ X : Fin N → Space (n+1),
      spaced δ X → χ * (∑ i, power (polyField f) (wave k (X i))) /
        scale k δ χ (n+1 : ℕ) N ≤ polyBound δ f + ε

theorem selected_of_polynomial (hm : n+1 = 2 ∨ n+1 = 3) (hδ : 0 < δ)
    (hd : d ≠ 0) (hp : PolynomialPower n k δ χ) :
    SelectedTests d k δ χ := by
  obtain ⟨ht,_⟩ := selected_identity hm hδ hd
  have hpair : 0 < pairingSq (n+1 : ℕ) d := by
    have hm1 : 1 < ((n+1 : ℕ):ℝ) := by exact_mod_cast (show 1 < n+1 by omega)
    have hi := peak_moment_pos (m := ((n+1 : ℕ) : ℝ)) (by positivity) hd
    rw [pairingSq, dual_pairing hm1 (Lp.memLp d) (antipode_preserving _) antipode_involutive]
    exact pow_pos (half_pos hi) 2
  obtain ⟨f,hf,hB⟩ := polynomial_approximation hm hδ d
  have hpos : 0 < ((n+1 : ℕ):ℝ) * selectedLevel δ d := by positivity
  obtain ⟨J,hJ⟩ := eventually_atTop.1
    ((hf.eventually (lt_mem_nhds hpair)).and (hB.eventually (lt_mem_nhds hpos)))
  have hshift : Tendsto (fun j : ℕ => j + J) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
  refine ⟨fun j => polyField (f (j+J)), fun j => polyBound δ (f (j+J)),
    hf.comp hshift, hB.comp hshift, ?_⟩
  intro j
  obtain ⟨hw,hb⟩ := hJ (j+J) (Nat.le_add_left _ _)
  have hw' : polyField (f (j+J)) ≠ 0 := by
    intro hz
    simp [hz] at hw
  exact ⟨hw',hb,hp _ hw'⟩

/-- Physical lower endpoint from the fixed-polynomial power estimate.
No upper construction, growth bound, or angular density hypothesis is used. -/
theorem lower_of_polynomial (hm : n+1 = 2 ∨ n+1 = 3) (hk : 0 < k) (hδ : 0 < δ)
    (hc : 0 < χ) (hd : d ≠ 0) (hp : PolynomialPower n k δ χ)
    {r : ℝ} (hr : r < lower (directions (n+1)) antipode d (n+1 : ℕ) (coefficientAt (n+1))) :
    ∀ᶠ N in atTop, r < scaledError d k δ χ N :=
  physical_eventual_lower hm hk hδ hc hd (selected_of_polynomial hm hδ hd hp) hr

theorem interval_of_polynomial (hm : n+1 = 2 ∨ n+1 = 3) (hk : 0 < k) (hδ : 0 < δ)
    (hc : 0 < χ) (hd : d ≠ 0) (hp : PolynomialPower n k δ χ)
    (hdesign : ClippedConstructions d k δ χ) :
    let C := coefficientAt (n+1)
    let L := scaledError d k δ χ
    let m : ℝ := (n+1 : ℕ)
    let μ := directions (n+1)
    lower μ antipode d m C ≤ liminf L atTop ∧
    liminf L atTop ≤ limsup L atTop ∧
    limsup L atTop ≤ upper μ antipode d m C ∧
    upper μ antipode d m C ≤ 2 * lower μ antipode d m C ∧
    ((∀ᵐ u ∂μ, d u * d (antipode u) = 0) → Tendsto L atTop (𝓝 (exactCoefficient d))) :=
  physical_interval hm hk hδ hc hd (selected_of_polynomial hm hδ hd hp) hdesign

end Beamforming.Polar
end
