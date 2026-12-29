import SmoothTests

/-! Homogeneous envelopes and their exact thresholds for fixed angular polynomials. -/

open MeasureTheory Set Filter Topology
open Beamforming.Rigidity Beamforming.Profile Beamforming.Packing
open scoped Classical
noncomputable section
namespace Beamforming.Polar

variable {n : ℕ}

/-- General Euclidean power envelope pulled back to packing coordinates. -/
def spatialWeight (δ : ℝ) (Z : Direction (Space (n+1)) → ℝ) : Vec (n+1) → ℝ :=
  weight n (fun u => amplitude (n+1 : ℕ) (unitBall (n+1)) (waveConstant (n+1)) δ *
    Z u ^ 2) ∘ euclidean (n+1)

def polyWeight (δ : ℝ) (f : polynomials (n+1)) : Vec (n+1) → ℝ :=
  spatialWeight δ (envelope antipode f.val)

lemma physical_amplitude_pos {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    0 < amplitude (n+1 : ℕ) (unitBall (n+1)) (waveConstant (n+1)) δ := by
  have hv : 0 < unitBall (n+1) := ballVolume_pos _
  unfold amplitude waveConstant area
  positivity

lemma spatialWeight_nonneg {δ : ℝ} (hδ : 0 < δ)
    (Z : Direction (Space (n+1)) → ℝ) (x : Vec (n+1)) : 0 ≤ spatialWeight δ Z x :=
  weight_nn (fun _ => mul_nonneg (physical_amplitude_pos hδ n).le (sq_nonneg _)) _

lemma polyWeight_nonneg {δ : ℝ} (hδ : 0 < δ) (f : polynomials (n+1)) (x : Vec (n+1)) :
    0 ≤ polyWeight δ f x :=
  spatialWeight_nonneg hδ (envelope antipode f.val) x

lemma polyEnvelope_continuous (f : polynomials (n+1)) :
    Continuous (envelope antipode f.val) := by
  have hA : Continuous (antipode (E := Space (n+1))) :=
    continuous_subtype_val.neg.subtype_mk _
  exact f.val.continuous.norm.add (f.val.continuous.comp hA).norm

lemma weight_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Direction E → ℝ} (hB : Continuous B) :
    ContinuousOn (weight n B) {0}ᶜ := by
  rw [continuousOn_iff_continuous_restrict]
  have he : ({0}ᶜ : Set E).restrict (weight n B) =
      fun y => B (homeomorphUnitSphereProd E y).1 / ‖y.val‖^n := by
    funext y
    simp [weight, show y.val ≠ 0 from y.property]
  rw [he]
  exact (hB.comp (homeomorphUnitSphereProd E).continuous.fst).div
    (continuous_subtype_val.norm.pow _) (fun y => pow_ne_zero _ (norm_ne_zero_iff.mpr y.property))

lemma polyWeight_continuousOn (δ : ℝ) (f : polynomials (n+1)) :
    ContinuousOn (polyWeight δ f) {0}ᶜ := by
  have he : Continuous (euclidean (n+1)) := PiLp.continuous_toLp _ _
  refine (weight_continuousOn
    (continuous_const.mul ((polyEnvelope_continuous f).pow 2))).comp he.continuousOn ?_
  intro x hx
  exact fun heq => hx ((euclidean (n+1)).injective
    (show euclidean (n+1) x = euclidean (n+1) 0 from heq))

lemma weight_homogeneous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Direction E → ℝ) (x : E) (t : ℝ) (ht : 0 < t) :
    weight n B (t⁻¹ • x) = t^n * weight n B x := by
  by_cases hx : x = 0
  · simp [hx,weight]
  have htx : t⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero ht.ne') hx
  have hnorm : ‖t⁻¹ • x‖ = t⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le]
  have hu : (homeomorphUnitSphereProd E ⟨t⁻¹ • x,htx⟩).1 =
      (homeomorphUnitSphereProd E ⟨x,hx⟩).1 := by
    apply Subtype.ext
    rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_fst_coe]
    change ‖t⁻¹ • x‖⁻¹ • (t⁻¹ • x) = ‖x‖⁻¹ • x
    rw [hnorm, mul_inv_rev, inv_inv, smul_smul, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
  rw [weight, dif_neg htx, weight, dif_neg hx, hu, hnorm, mul_pow, inv_pow]
  field_simp

lemma polyWeight_homogeneous (δ : ℝ) (f : polynomials (n+1)) (x : Vec (n+1))
    (t : ℝ) (ht : 0 < t) : polyWeight δ f (t⁻¹ • x) = t^n * polyWeight δ f x :=
  weight_homogeneous (n := n)
    (fun u => amplitude (n+1 : ℕ) (unitBall (n+1)) (waveConstant (n+1)) δ *
      envelope antipode f.val u ^ 2) (euclidean (n+1) x) t ht

def spatialLevel (δ : ℝ) (Z : Direction (Space (n+1)) → ℝ) : ℝ :=
  cutoff (n+1 : ℕ) (amplitude (n+1 : ℕ) (unitBall (n+1)) (waveConstant (n+1)) δ)
    (centerDensity (n+1) δ) (unitBall (n+1))
    (∫ u, Z u ^ dualExp (n+1 : ℕ) ∂directions (n+1))

theorem spatial_threshold (hm : n+1 = 2 ∨ n+1 = 3) {δ : ℝ} (hδ : 0 < δ)
    {Z : Direction (Space (n+1)) → ℝ} (hmeas : Measurable Z) (hZ : ∀ u, 0 ≤ Z u)
    (hz : Integrable (fun u => Z u ^ dualExp (n+1 : ℕ)) (directions (n+1)))
    (hi : 0 < ∫ u, Z u ^ dualExp (n+1 : ℕ) ∂directions (n+1)) :
    let W := spatialWeight δ Z
    let ν := centerDensity (n+1) δ
    let τ := spatialLevel δ Z
    Threshold volume W ν τ ∧ (∫ x, W x * filled W ν τ x) =
      powerFactor (n+1) δ * lpSq (directions (n+1)) (dualExp (n+1 : ℕ)) Z := by
  obtain ⟨hv,_,hβ⟩ := constants_pos hm
  have hdim : Module.finrank ℝ (Space (n+1)) = n+1 := by simp [Space]
  have hν : 0 < centerDensity (n+1) δ := by unfold centerDensity density; positivity
  have hc := physical_amplitude_pos hδ n
  have hp := cutoff_power (a := waveConstant (n+1))
    (by exact_mod_cast (show 1 < n+1 by omega) : 1 < ((n+1 : ℕ) : ℝ)) hv hβ hδ hi.le
  simp only [Nat.cast_succ] at hz hi hc
  obtain ⟨ht,hp'⟩ := homogeneous_threshold hdim (by omega) hc hν hmeas hZ hz hi
  obtain ⟨ht',hw⟩ := pull_threshold (coordinates_preserving (n+1)) ht
  dsimp only [spatialWeight,spatialLevel]
  simp only [Nat.cast_succ] at hp ⊢
  refine ⟨ht',hw.trans (hp'.trans ?_)⟩
  simp only [centerDensity,powerFactor,Nat.cast_succ]
  exact hp

theorem polynomial_threshold (hm : n+1 = 2 ∨ n+1 = 3) {δ : ℝ} (hδ : 0 < δ)
    {f : polynomials (n+1)} (hf : polyField f ≠ 0) :
    Threshold volume (polyWeight δ f) (centerDensity (n+1) δ) (polyLevel δ f) ∧
    (∫ x, polyWeight δ f x * filled (polyWeight δ f) (centerDensity (n+1) δ) (polyLevel δ f) x)
      = polyBound δ f := by
  let Z := envelope antipode f.val
  let q := dualExp (n+1 : ℕ)
  have hq : 0 < q := dual_pos (by exact_mod_cast (show 1 < n+1 by omega))
  have hZ : ∀ u, 0 ≤ Z u := fun _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcont : Continuous (fun u => Z u ^ q) :=
    (polyEnvelope_continuous f).rpow_const (fun _ => Or.inr hq.le)
  have hz : Integrable (fun u => Z u ^ q) (directions (n+1)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine spatial_threshold hm hδ (polyEnvelope_continuous f).measurable hZ hz ?_
  have hnn : 0 ≤ (fun u => Z u ^ q) := fun u => Real.rpow_nonneg (hZ u) _
  refine (integral_nonneg hnn).lt_of_ne ?_
  intro he
  have hzero := (integral_eq_zero_iff_of_nonneg hnn hz).mp he.symm
  apply hf
  apply Lp.ext
  have hpoly : polyField f =ᵐ[directions (n+1)] f.val := ContinuousMap.coeFn_toLp _ _
  filter_upwards [hzero,hpoly,Lp.coeFn_zero ℂ 2 (directions (n+1))] with u hu hp h0
  rw [hp,h0]
  apply norm_eq_zero.mp
  have hzu : Z u = 0 := (Real.rpow_eq_zero (hZ u) hq.ne').mp hu
  exact le_antisymm ((le_add_of_nonneg_right (norm_nonneg _)).trans_eq hzu) (norm_nonneg _)

end Beamforming.Polar
end
