import Rigidity
import DualProfile
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The threshold computation in polar coordinates

Write m = n+1 so the Jacobian uses the natural exponent n. The radial
change of variables is derived from Mathlib's Haar sphere decomposition.
Only the integrals of the angular moment and its selected radial powers
are needed. The value of the singular envelope at the origin is set to zero.
-/

open MeasureTheory Set Metric Filter
open scoped Classical
open Beamforming.Rigidity Beamforming.Profile
noncomputable section
namespace Beamforming.Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

abbrev Direction (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

/-- Polar integration with the Jacobian inside the radial integral. -/
lemma polar_integral {n : ℕ} (hdim : Module.finrank ℝ E = n+1)
    {F : E → ℝ} (hF : Measurable F) (hpos : ∀ x, 0 ≤ F x)
    {G : Direction E → ℝ} (hG : Integrable G μ.toSphere)
    (hGn : ∀ u, 0 ≤ G u)
    (hr : ∀ u : Direction E, IntegrableOn (fun r : ℝ => r^n * F (r • u.val)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), r^n * F (r • u.val)) = G u) :
    Integrable F μ ∧ ∫ x, F x ∂μ = ∫ u, G u ∂μ.toSphere := by
  let H := fun p : Direction E × Ioi (0 : ℝ) => ENNReal.ofReal (F (p.2.val • p.1.val))
  have hH : Measurable H := (hF.comp ((measurable_subtype_coe.comp measurable_snd).smul
    (measurable_subtype_coe.comp measurable_fst))).ennreal_ofReal

  have polar := μ.measurePreserving_homeomorphUnitSphereProd
  rw [hdim, Nat.add_sub_cancel] at polar
  have h : (∫⁻ x, ENNReal.ofReal (F x) ∂μ) = ∫⁻ u, ENNReal.ofReal (G u) ∂μ.toSphere := by
    calc
      _ = ∫⁻ x : ({0}ᶜ : Set E), ENNReal.ofReal (F x.val) ∂(μ.comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl
          (fun x => ENNReal.ofReal (F x)), restrict_compl_singleton]
      _ = ∫⁻ p, H p ∂μ.toSphere.prod (.volumeIoiPow n) := by
        rw [← polar.map_eq, lintegral_map hH polar.measurable]
        apply lintegral_congr
        intro x
        change _ = ENNReal.ofReal (F (((homeomorphUnitSphereProd E).symm
          (homeomorphUnitSphereProd E x)).val))
        rw [Homeomorph.symm_apply_apply]
      _ = _ := by
        rw [lintegral_prod _ hH.aemeasurable]
        apply lintegral_congr
        intro u
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
          (measurable_subtype_coe.pow_const _).ennreal_ofReal
          (show Measurable (fun r => H (u,r)) from hH.comp (measurable_const.prodMk measurable_id))]
        rw [← (hr u).2, ofReal_integral_eq_lintegral_ofReal (hr u).1]
        · rw [← lintegral_subtype_comap measurableSet_Ioi]
          apply lintegral_congr
          intro r
          exact (ENNReal.ofReal_mul (pow_nonneg (le_of_lt r.property) n)).symm
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr'
          exact mul_nonneg (pow_nonneg (le_of_lt hr') _) (hpos _)
  have hf : 0 ≤ᵐ[μ] F := ae_of_all μ hpos
  have hg : 0 ≤ᵐ[μ.toSphere] G := ae_of_all _ hGn
  refine ⟨⟨hF.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hf).mpr ?_⟩, ?_⟩
  · rw [h]
    exact (hasFiniteIntegral_iff_ofReal hg).mp hG.hasFiniteIntegral
  · rw [integral_eq_lintegral_of_nonneg_ae hf hF.aestronglyMeasurable, h,
      ← integral_eq_lintegral_of_nonneg_ae hg hG.aestronglyMeasurable]

/-- A monomial truncated at the radius of a single ray. -/
lemma radial_monomial {F : ℝ → ℝ} {R b : ℝ} {n : ℕ} (hR : 0 ≤ R)
    (hF : ∀ r, 0 < r → F r = if r < R then b * r^n else 0) :
    IntegrableOn F (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), F r) = b * (R^(n+1) / (n+1)) := by
  let f : ℝ → ℝ := fun r => b * r^n
  have he : F =ᵐ[volume.restrict (Ioi 0)] (Ioo 0 R).indicator f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simp [hF r hr, Set.indicator, f, show 0 < r from hr]
  unfold IntegrableOn
  rw [integrable_congr he, integral_congr_ae he, integrable_indicator_iff measurableSet_Ioo,
    integral_indicator measurableSet_Ioo]
  unfold IntegrableOn
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  constructor
  · exact ((intervalIntegral.intervalIntegrable_pow n).1.const_mul b : IntegrableOn f (Ioc 0 R))
  · unfold f
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hR, integral_pow]
    simp

/-- A power envelope represented by its nonnegative amplitude B on the sphere. -/
def weight (n : ℕ) (B : Direction E → ℝ) (y : E) : ℝ :=
  if h : y = 0 then 0 else
    B (homeomorphUnitSphereProd E ⟨y, h⟩).1 / ‖y‖^n

variable {B R : Direction E → ℝ} {ν τ : ℝ} {n : ℕ}

omit [Nontrivial E] in
lemma weight_meas (hB : Measurable B) : Measurable (weight n B) := by
  apply measurable_of_measurable_on_compl_singleton 0
  have he : weight n B ∘ (Subtype.val : ({0}ᶜ : Set E) → E) =
      fun y => B (homeomorphUnitSphereProd E y).1 / ‖y.val‖^n := by
    funext y
    simp [weight, show y.val ≠ 0 from y.property]
  change Measurable (weight n B ∘ (Subtype.val : ({0}ᶜ : Set E) → E))
  rw [he]
  exact (hB.comp (measurable_fst.comp (homeomorphUnitSphereProd E).measurable)).div
    (measurable_subtype_coe.norm.pow_const _)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
lemma weight_nn (hn : ∀ u, 0 ≤ B u) (x : E) : 0 ≤ weight n B x := by
  unfold weight
  split
  · exact le_rfl
  · exact div_nonneg (hn _) (pow_nonneg (norm_nonneg _) _)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
lemma weight_ray (n : ℕ) (B : Direction E → ℝ) (u : Direction E) {r : ℝ} (hr : 0 < r) :
    weight n B (r • u.val) = B u / r^n := by
  let z : Direction E × Ioi (0 : ℝ) := (u, ⟨r, hr⟩)
  let x := (homeomorphUnitSphereProd E).symm z
  have hx : x.val = r • u.val := homeomorphUnitSphereProd_symm_apply_coe E z
  have hv : ‖x.val‖ = r := by
    rw [← homeomorphUnitSphereProd_apply_snd_coe, show homeomorphUnitSphereProd E x = z from
      (homeomorphUnitSphereProd E).apply_symm_apply _]
  rw [← hx, weight, dif_neg (show x.val ≠ 0 from x.property), hv]
  change B (homeomorphUnitSphereProd E x).1 / r^n = _
  rw [show homeomorphUnitSphereProd E x = z from
    (homeomorphUnitSphereProd E).apply_symm_apply _]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
/-- The radial level equals the bounding radius on every nonzero ray.
The equivalence also covers directions with zero amplitude. -/
lemma weight_characterization (hn : 0 < n) (ht : 0 < τ)
    (hR : ∀ u, 0 ≤ R u) (he : ∀ u, B u = τ * R u ^ n)
    (u : Direction E) {r : ℝ} (hr : 0 < r) :
    (τ < weight n B (r • u.val) ↔ r < R u) ∧
    (weight n B (r • u.val) = τ ↔ r = R u) := by
  rw [weight_ray n B u hr, he u, lt_div_iff₀ (pow_pos hr n), div_eq_iff (pow_pos hr n).ne',
    mul_lt_mul_iff_right₀ ht, pow_lt_pow_iff_left₀ hr.le (hR u) hn.ne']
  rw [mul_right_inj' ht.ne', pow_left_inj₀ (hR u) hr.le hn.ne']
  exact ⟨Iff.rfl,eq_comm⟩

/-- Selection at a prescribed star radius, after radial integration. -/
theorem threshold_from_radius (hdim : Module.finrank ℝ E = n+1) (hn : 0 < n)
    (hν : 0 < ν) (ht : 0 < τ) (hB : Measurable B)
    (hR : ∀ u, 0 ≤ R u) (he : ∀ u, B u = τ * R u ^ n)
    (hri : Integrable (fun u => R u ^ (n+1)) μ.toSphere)
    (hmass : (∫ u, R u ^ (n+1) ∂μ.toSphere) = (n+1 : ℝ) / ν) :
    Threshold μ (weight n B) ν τ ∧
    (∫ x, weight n B x * filled (weight n B) ν τ x ∂μ) = (n+1 : ℝ) * τ := by
  have hW := weight_meas (n := n) hB
  have hN : ∀ x, 0 ≤ weight n B x := weight_nn (fun u => by
    rw [he u]; exact mul_nonneg ht.le (pow_nonneg (hR u) _))
  have hfill : Measurable (filled (weight n B) ν τ) :=
    Measurable.ite (measurableSet_lt measurable_const hW) measurable_const measurable_const
  have hfpos : ∀ x, 0 ≤ filled (weight n B) ν τ x := by
    intro x
    unfold filled
    split <;> positivity
  have hmass' := polar_integral (μ := μ) hdim hfill hfpos
    (hri.const_mul (ν / (n+1 : ℝ))) (fun u => mul_nonneg (by positivity) (pow_nonneg (hR u) _))
    (by
      intro u
      have h := radial_monomial (n := n) (b := ν) (R := R u)
        (F := fun r => r ^ n * filled (weight n B) ν τ (r • u.val)) (hR u) (by
          intro r hr
          dsimp only
          simp only [filled, (weight_characterization hn ht hR he u hr).1]
          split <;> ring)
      exact ⟨h.1, h.2.trans (by ring)⟩)
  have hp := polar_integral (μ := μ) hdim (hW.mul hfill)
    (fun x => mul_nonneg (hN x) (hfpos x)) (hri.const_mul (ν * τ))
    (fun u => mul_nonneg (by positivity) (pow_nonneg (hR u) _))
    (by
      intro u
      have h := radial_monomial (n := 0) (b := ν * B u) (R := R u)
        (F := fun r => r ^ n * (weight n B (r • u.val) * filled (weight n B) ν τ (r • u.val)))
        (hR u) (by
          intro r hr
          dsimp only
          simp only [filled, (weight_characterization hn ht hR he u hr).1]
          rw [weight_ray n B u hr]
          split
          · field_simp
          · ring)
      refine ⟨h.1, h.2.trans ?_⟩
      rw [he, pow_succ (R u) n]
      norm_num
      ring)
  refine ⟨⟨ht,hν,hW,ae_of_all _ hN,?_,hmass'.1,?_,hp.1⟩,?_⟩
  · let S := {x | weight n B x = τ}
    have hs : MeasurableSet S := measurableSet_eq_fun hW measurable_const
    have hz := polar_integral (μ := μ) hdim
      (measurable_const.indicator hs : Measurable (S.indicator (fun _ => (1 : ℝ))))
      (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (integrable_zero _ _ _) (fun _ => le_rfl) (by
        intro u
        have heq : (fun r : ℝ => r^n * S.indicator (fun _ => (1 : ℝ)) (r • u.val))
            =ᵐ[volume.restrict (Ioi 0)] fun _ => 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi,
            ae_restrict_of_ae (show ∀ᵐ r ∂volume, r ≠ R u by simp [ae_iff])] with r hr hne
          have hnot : r • u.val ∉ S :=
            mt (weight_characterization hn ht hR he u hr).2.mp hne
          simp [Set.indicator_of_notMem hnot]
        exact ⟨(integrable_zero _ _ _).congr heq.symm, (integral_congr_ae heq).trans (by simp)⟩)
    have hzero := (integral_eq_zero_iff_of_nonneg
      (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hz.1).mp (hz.2.trans (by simp))
    change μ S = 0
    apply measure_mono_null _ (ae_iff.mp hzero)
    intro x hx
    simp [hx]
  · rw [hmass'.2, integral_const_mul, hmass]
    field_simp
  · rw [hp.2, integral_const_mul, hmass]
    field_simp

end Beamforming.Polar
end

/-! Normalized spherical measure and the homogeneous power envelope. -/

open MeasureTheory Set Metric Filter
open scoped Pointwise
open Beamforming.Rigidity Beamforming.Profile
noncomputable section
namespace Beamforming.Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Probability measure obtained by normalizing the Haar surface measure. -/
def angular (μ : Measure E) : Measure (Direction E) :=
  (μ.toSphere univ)⁻¹ • μ.toSphere

lemma area_ne_zero (μ : Measure E) [μ.IsAddHaarMeasure] :
    μ.toSphere univ ≠ 0 :=
  mt Measure.measure_univ_eq_zero.mp μ.toSphere_ne_zero

instance (μ : Measure E) [μ.IsAddHaarMeasure] : IsProbabilityMeasure (angular μ) where
  measure_univ := by
    rw [angular, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (area_ne_zero μ) (measure_ne_top _ _)]

def ballVolume (μ : Measure E) : ℝ := μ.real (ball 0 1)

omit [BorelSpace E] [Nontrivial E] in
lemma ballVolume_pos (μ : Measure E) [μ.IsAddHaarMeasure] : 0 < ballVolume μ :=
  ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne

lemma surface_integral (f : Direction E → ℝ) :
    (∫ u, f u ∂μ.toSphere) =
      (Module.finrank ℝ E : ℝ) * ballVolume μ * ∫ u, f u ∂angular μ := by
  rw [angular, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ballVolume, ← μ.toSphere_real_apply_univ, measureReal_def, ← mul_assoc,
    mul_inv_cancel₀ (ENNReal.toReal_pos (area_ne_zero μ) (measure_ne_top _ _)).ne', one_mul]

def antipode (u : Direction E) : Direction E :=
  ⟨-u.val, by simp⟩

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
lemma antipode_involutive : Function.Involutive (antipode (E := E)) :=
  fun u => Subtype.ext (neg_neg u.val)

omit [Nontrivial E] in
lemma antipode_preserving (μ : Measure E) [μ.IsAddHaarMeasure] :
    MeasurePreserving antipode (angular μ) (angular μ) := by
  have ha : Measurable (antipode (E := E)) :=
    measurable_subtype_coe.neg.subtype_mk
  refine ⟨ha, ?_⟩
  ext s hs
  rw [Measure.map_apply ha hs, angular, Measure.smul_apply, Measure.smul_apply,
    μ.toSphere_apply' (ha hs), μ.toSphere_apply' hs]
  have hset : ((↑) '' (antipode ⁻¹' s) : Set E) = -((↑) '' s : Set E) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨antipode u, hu, rfl⟩
    · rintro ⟨u, hu, eq⟩
      refine ⟨antipode u, ?_, ?_⟩
      · simpa [mem_preimage, antipode_involutive u] using hu
      · exact (congrArg Neg.neg eq).trans (neg_neg x)
  have hneg (T : Set E) : μ (-T) = μ T := by
    simpa [abs_pow] using μ.addHaar_smul (-1) T
  rw [hset, Set.smul_neg, hneg]

/-- Threshold for the homogeneous envelope in dimension n+1. -/
def cutoff (m c ν V I : ℝ) := c * (ν * V * I) ^ (1 - 1/m)

def rayRadius (n : ℕ) (c τ z : ℝ) := (c / τ * z^2) ^ ((n : ℝ)⁻¹)

lemma radius_volume {n : ℕ} (hn : 0 < n) {z c ν V I : ℝ}
    (hz : 0 ≤ z) (hc : 0 < c) (hν : 0 < ν) (hV : 0 < V) (hi : 0 < I) :
    rayRadius n c (cutoff (n+1 : ℝ) c ν V I) z ^ (n+1) =
      (ν * V * I)⁻¹ * z ^ dualExp (n+1 : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < ν * V * I := by positivity
  have hb : c / cutoff (n+1 : ℝ) c ν V I =
      (ν * V * I) ^ (-(1 - 1/(n+1 : ℝ))) := by
    rw [cutoff, Real.rpow_neg ha.le]
    field_simp
  rw [rayRadius, hb, ← Real.rpow_mul_natCast (by positivity), Nat.cast_succ,
    Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_mul ha.le,
    show -(1 - 1 / ((n:ℝ) + 1)) * ((n:ℝ)⁻¹ * (n+1)) = -1 by field_simp; ring,
    Real.rpow_neg_one, ← Real.rpow_natCast_mul hz]
  unfold dualExp
  rw [show ((2 : ℕ) : ℝ) * ((n:ℝ)⁻¹ * (n+1)) = 2 * (n+1 : ℝ) / (n+1-1 : ℝ) by
    push_cast
    rw [add_sub_cancel_right]
    field_simp]

/-- The chosen level has unit capped mass, no boundary mass and weighted mass mτ. -/
theorem homogeneous_threshold {n : ℕ} (hdim : Module.finrank ℝ E = n+1) (hn : 0 < n)
    {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν)
    {Z : Direction E → ℝ} (hZ : Measurable Z) (hpos : ∀ u, 0 ≤ Z u)
    (hz : Integrable (fun u => Z u ^ dualExp (n+1 : ℝ)) (angular μ))
    (hi : 0 < ∫ u, Z u ^ dualExp (n+1 : ℝ) ∂angular μ) :
    let τ := cutoff (n+1 : ℝ) c ν (ballVolume μ) (∫ u, Z u ^ dualExp (n+1 : ℝ) ∂angular μ)
    let W := weight n (fun u => c * Z u ^ 2)
    Threshold μ W ν τ ∧
      (∫ x, W x * filled W ν τ x ∂μ) = (n+1 : ℝ) * τ := by
  let V := ballVolume μ
  let I := ∫ u, Z u ^ dualExp (n+1 : ℝ) ∂angular μ
  let τ := cutoff (n+1 : ℝ) c ν V I
  let R := fun u => rayRadius n c τ (Z u)
  have hV : 0 < V := ballVolume_pos μ
  have hI : 0 < I := hi
  have ht : 0 < τ := by unfold τ cutoff; positivity
  have he (u : Direction E) : c * Z u ^ 2 = τ * R u ^ n := by
    unfold R rayRadius
    rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
    field_simp
  have hR : (fun u => R u ^ (n+1)) = fun u =>
      (ν * V * I)⁻¹ * Z u ^ dualExp (n+1 : ℝ) :=
    funext fun u => radius_volume hn (hpos u) hc hν hV hI
  refine threshold_from_radius hdim hn hν ht (measurable_const.mul (hZ.pow_const _))
    (R := R) (fun u => by unfold R rayRadius; positivity) he ?_ ?_
  · rw [hR]
    apply Integrable.const_mul
    exact (integrable_smul_measure (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr (area_ne_zero μ))).mp hz
  · rw [hR, surface_integral, hdim, Nat.cast_succ, integral_const_mul]
    change ((n : ℝ)+1) * V * ((ν*V*I)⁻¹ * I) = _
    field_simp

end Beamforming.Polar
end
