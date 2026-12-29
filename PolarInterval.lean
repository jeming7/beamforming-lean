import PolarSpace

/-!
# Reduction of Theorem 1 to the selected test and a single family of designs

The lower estimate concerns approximants to one explicit dual test. The upper
estimate only uses the clipped optimal profile. The field-power estimate and
the discrete design construction remain analytic inputs.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace
open Beamforming.Profile Beamforming.Asymptotic
noncomputable section
namespace Beamforming.Polar

variable {n : ℕ} {k δ χ : ℝ} {d : Fields (n+1)}

def coefficientAt (m : ℕ) : ℝ :=
  coefficient m (unitBall m) (waveConstant m) (packingConstant m)

def scaledError {n : ℕ} (d : Fields (n+1)) (k δ χ : ℝ) :=
  scaled (wave k) d k δ χ (n+1 : ℕ)

/-- Approximation is only at the level of the L² pairing and the uniform
test-power bound. The envelope is evaluated through its integral. -/
def SelectedTests (d : Fields (n+1)) (k δ χ : ℝ) : Prop :=
  ∃ (w : ℕ → Fields (n+1)) (B : ℕ → ℝ),
    Tendsto (fun j => ‖⟪w j,d⟫_ℂ‖^2) atTop (𝓝 (pairingSq (n+1 : ℕ) d)) ∧
    Tendsto B atTop (𝓝 (((n+1 : ℕ) : ℝ) * selectedLevel δ d)) ∧
    ∀ j, w j ≠ 0 ∧ 0 < B j ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ X : Fin N → Space (n+1),
        spaced δ X → χ * (∑ i, power (w j) (wave k (X i))) /
          scale k δ χ (n+1 : ℕ) N ≤ B j + ε

/-- Only the sequence of clipped radii at positive integer truncation levels
is needed for achievability. The tolerance in Construction permits smoothing. -/
def ClippedConstructions (d : Fields (n+1)) (k δ χ : ℝ) : Prop :=
  let b := rms antipode d
  ∀ j : ℕ, Construction (wave k) d k δ χ (n+1 : ℕ) (coefficientAt (n+1))
    (radial (directions (n+1)) (n+1 : ℕ) b (clipped (n+1 : ℕ) b (j+1)))

lemma selected_identity (hm : n+1 = 2 ∨ n+1 = 3) (hδ : 0 < δ) (hd : d ≠ 0) :
    let L := lower (directions (n+1)) antipode d (n+1 : ℕ) (coefficientAt (n+1))
    0 < selectedLevel δ d ∧ pairingSq (n+1 : ℕ) d =
      L * (((n+1 : ℕ) : ℝ) * selectedLevel δ d) := by
  obtain ⟨_,ha,hβ⟩ := constants_pos hm
  have hdim : Module.finrank ℝ (Space (n+1)) = n+1 := by simp [Space]
  obtain ⟨ht,_,_,he⟩ := selected_threshold hdim (by omega) ha hβ hδ hd
  simp only [selectedLevel, coefficientAt, Nat.cast_succ]
  exact ⟨ht.positive,he⟩

lemma selected_lower (hm : n+1 = 2 ∨ n+1 = 3) (hk : 0 < k) (hδ : 0 < δ)
    (hc : 0 < χ) (hd : d ≠ 0)
    (hex : ∀ᶠ N in atTop, ∃ X : Fin N → Space (n+1), spaced δ X)
    (hbounded : atTop.IsBoundedUnder (· ≤ ·) (scaledError d k δ χ))
    (htests : SelectedTests d k δ χ) :
    lower (directions (n+1)) antipode d (n+1 : ℕ) (coefficientAt (n+1)) ≤
      liminf (scaledError d k δ χ) atTop := by
  obtain ⟨ht,he⟩ := selected_identity hm hδ hd
  have hs := inv_scale_limit (by positivity : 0 < ((n+1 : ℕ) : ℝ)) hk hδ hc
  apply le_of_mul_le_mul_right _ (show 0 < ((n+1 : ℕ) : ℝ) * selectedLevel δ d by positivity)
  rw [← he]
  obtain ⟨w,B,hw,hB,hj⟩ := htests
  refine le_of_tendsto_of_tendsto' hw (hB.const_mul _) ?_
  intro j
  obtain ⟨hwj,hBj,hpj⟩ := hj j
  exact (div_le_iff₀ hBj).mp
    (lower_from_power hk hδ hc hex hbounded (w j) hwj hBj hs hpj)

lemma clipped_designs (hm : n+1 = 2 ∨ n+1 = 3) (hd : ClippedConstructions d k δ χ) :
    ∀ v ∈ values (directions (n+1)) (n+1 : ℕ) (rms antipode d),
      Construction (wave k) d k δ χ (n+1 : ℕ) (coefficientAt (n+1)) v := by
  let m : ℝ := (n+1 : ℕ)
  let C := coefficientAt (n+1)
  let b := rms antipode d
  let μ := directions (n+1)
  have hA := antipode_preserving (volume : Measure (Space (n+1)))
  have hm0 : 0 < m := by unfold m; positivity
  obtain ⟨hv,ha,hβ⟩ := constants_pos hm
  have hC : 0 < C := by unfold C coefficientAt coefficient; positivity
  have hb := rms_nn antipode d
  have hd' := Lp.memLp d
  have hbp := (profile_int hd' hA hm0).2
  have hd2 : Integrable (fun x => ‖d x‖ ^ 2) μ := by
    simpa using hd'.integrable_norm_rpow'
  have hA2 : Integrable (fun x => ‖d (antipode x)‖ ^ 2) μ := (hA.integrable_comp hd2.1).mpr hd2
  have hb2 : Integrable (fun x => b x ^ 2) μ :=
    ((hd2.add hA2).div_const (2:ℝ)).congr (ae_of_all μ fun x =>
      (Real.sq_sqrt (by positivity : 0 ≤ (‖d x‖ ^ 2 + ‖d (antipode x)‖ ^ 2)/2)).symm)
  have hbm : AEMeasurable b μ := ((hd2.1.aemeasurable.add hA2.1.aemeasurable).div_const 2).sqrt
  have hlim := (clipped_limit hm0 hb hb2 hbm hbp).const_mul C
  have hj : Tendsto (fun j : ℕ => (j:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  intro v hv' ε hε
  have hv0 := (profile_infimum hd' hA hm0).1 hv'
  have hv1 : C * lpSq μ (exponent m) b < C * v + ε / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv0 hC.le)
      (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨j,hj'⟩ := ((hlim.comp hj).eventually (gt_mem_nhds hv1)).exists
  change C * radial μ m b (clipped m b ((j:ℝ)+1)) < C*v+ε/2 at hj'
  filter_upwards [hd j (ε/2) (half_pos hε)] with N hN
  obtain ⟨X,w,hX,hw,hvar⟩ := hN
  refine ⟨X,w,hX,hw.trans (half_le_self hε.le),hvar.trans ?_⟩
  change C * radial μ m b (clipped m b ((j:ℝ)+1)) + ε / 2 ≤ C * v + ε
  linarith

/-- Physical interval from the analytic estimates for the single selected
test and clipped radii. No bound on the scaled optimum is required as an input. -/
theorem physical_interval (hm : n+1 = 2 ∨ n+1 = 3) (hk : 0 < k) (hδ : 0 < δ)
    (hc : 0 < χ) (hd : d ≠ 0)
    (htests : SelectedTests d k δ χ) (hdesign : ClippedConstructions d k δ χ) :
    let C := coefficientAt (n+1)
    let L := scaledError d k δ χ
    let m : ℝ := (n+1 : ℕ)
    let μ := directions (n+1)
    lower μ antipode d m C ≤ liminf L atTop ∧
    liminf L atTop ≤ limsup L atTop ∧
    limsup L atTop ≤ upper μ antipode d m C ∧
    upper μ antipode d m C ≤ 2 * lower μ antipode d m C ∧
    ((∀ᵐ u ∂μ, d u * d (antipode u) = 0) → Tendsto L atTop (𝓝 (exactCoefficient d))) := by
  have hm0 : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  obtain ⟨hv,ha,hβ⟩ := constants_pos hm
  have hC : 0 < coefficientAt (n+1) := by unfold coefficientAt coefficient; positivity
  have hA := antipode_preserving (volume : Measure (Space (n+1)))
  have hd' := Lp.memLp d
  obtain ⟨hb,hu,hupper⟩ := upper_from_profiles hd' hA hm0 hk hδ hc hC (clipped_designs hm hdesign)
  have hex : ∀ᶠ N in atTop, ∃ X : Fin N → Space (n+1), spaced δ X := by
    filter_upwards [hdesign 0 1 one_pos] with N hN
    obtain ⟨X, _, hX, _⟩ := hN
    exact ⟨X,hX⟩
  have hl := selected_lower hm hk hδ hc hd hex hu htests
  exact ⟨hl, liminf_le_limsup hu hb, hupper, (factor_two hd' hA hm0 hC.le).2,
    fun hos => one_sided_limit hd' hA hm0 hos hb hu hl hupper⟩

/-- A finite subarray of a straight line is feasible for every N. -/
lemma line_layout (n N : ℕ) (hδ : 0 < δ) :
    ∃ X : Fin N → Space (n+1), spaced δ X := by
  let u : Space (n+1) := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  refine ⟨fun i => (δ * i.val) • u, ?_⟩
  intro i j hij
  have hdist : (1:ℝ) ≤ |(i.val:ℝ) - j.val| := by
    rcases lt_or_gt_of_ne hij with h|h
    · rw [abs_sub_comm]
      apply le_trans _ (le_abs_self _)
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast (Nat.succ_le_iff.mpr (show i.val < j.val from h))
    · apply le_trans _ (le_abs_self _)
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast (Nat.succ_le_iff.mpr (show j.val < i.val from h))
  rw [← sub_smul, ← mul_sub, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
  exact le_mul_of_one_le_right hδ.le hdist

/-- L²-only lower estimate. There is no boundedness or construction assumption. -/
theorem physical_eventual_lower (hm : n+1 = 2 ∨ n+1 = 3) (hk : 0 < k) (hδ : 0 < δ)
    (hc : 0 < χ) (hd : d ≠ 0) (htests : SelectedTests d k δ χ)
    {r : ℝ} (hr : r < lower (directions (n+1)) antipode d (n+1 : ℕ) (coefficientAt (n+1))) :
    ∀ᶠ N in atTop, r < scaledError d k δ χ N := by
  obtain ⟨ht,he⟩ := selected_identity hm hδ hd
  obtain ⟨w,B,hw,hB,hj⟩ := htests
  have hr' : r * (((n+1 : ℕ) : ℝ) * selectedLevel δ d) < pairingSq (n+1 : ℕ) d :=
    he.symm ▸ mul_lt_mul_of_pos_right hr (by positivity)
  obtain ⟨j,hj'⟩ := ((hB.const_mul r).eventually_lt hw hr').exists
  obtain ⟨hwj,hBj,hpj⟩ := hj j
  have hratio := (lt_div_iff₀ hBj).mpr hj'
  have hlim : Tendsto (fun e : ℝ => ‖⟪w j,d⟫_ℂ‖^2 / (B j+e+e)) (𝓝[>] 0)
      (𝓝 (‖⟪w j,d⟫_ℂ‖^2 / B j)) := by
    have hh : ContinuousAt (fun e : ℝ => ‖⟪w j,d⟫_ℂ‖^2 / (B j+e+e)) 0 :=
      continuousAt_const.div ((continuousAt_const.add continuousAt_id).add continuousAt_id)
        (by simpa using hBj.ne')
    simpa using hh.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  obtain ⟨ε,hrε,hε⟩ := ((hlim.eventually (lt_mem_nhds hratio)).and
    (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0))).exists
  change 0 < ε at hε
  have hscale := inv_scale_limit (by positivity : 0 < ((n+1 : ℕ) : ℝ)) hk hδ hc
  have hsmall : ∀ᶠ N in atTop, ‖w j‖^2 * (scale k δ χ (n+1 : ℕ) N)⁻¹ < ε :=
    (hscale.const_mul (‖w j‖^2)).eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hsmall, hpj ε hε, eventually_gt_atTop 0] with N hs hp hN
  have hsc : 0 < scale k δ χ (n+1 : ℕ) N := scale_pos hk hδ hc hN
  apply hrε.trans_le
  unfold scaledError scaled optimum
  rw [← div_le_iff₀' hsc]
  obtain ⟨X,hX⟩ := line_layout n N hδ
  refine le_csInf ⟨_, X,hX,0,rfl⟩ ?_
  rintro _ ⟨Y,hY,b,rfl⟩
  refine le_trans ?_ (dual_bound hc d (w j) hwj (wave k ∘ Y) b le_rfl)
  rw [div_div]
  apply div_le_div_of_nonneg_left (sq_nonneg _)
  · have := norm_pos_iff.mpr hwj
    unfold power
    positivity
  · have h' := (div_le_iff₀ hsc).mp (hp Y hY)
    rw [← div_eq_mul_inv] at hs
    have h'' := (div_lt_iff₀ hsc).mp hs
    simp only [Function.comp_apply]
    linarith only [h',h'']


lemma coefficient_two : coefficientAt 2 = Real.sqrt (Real.sqrt 3 * Real.pi / 8) := by
  obtain ⟨hv,_,ha,hβ⟩ := physical_constants_two
  rw [coefficientAt,hv,ha,hβ]
  unfold coefficient
  have hp : 0 < 2 / Real.sqrt 3 := by positivity
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, ← Real.rpow_mul_natCast Real.pi_pos.le,
    ← Real.rpow_mul_natCast hp.le]
  norm_num
  field_simp
  norm_num

lemma coefficient_three : coefficientAt 3 = (12 * Real.pi^2) ^ (-(1:ℝ) / 3) := by
  obtain ⟨hv,_,ha,hβ⟩ := physical_constants_three
  rw [coefficientAt,hv,ha,hβ]
  unfold coefficient
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  rw [div_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ Real.pi * 4 / 3),
    ← Real.rpow_mul_natCast (Real.sqrt_nonneg 2),
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ 12 * Real.pi ^ 2)]
  norm_num [Real.rpow_neg_one, Real.rpow_two, Real.sq_sqrt]
  field_simp
  norm_num

/-- The limiting superlevel set is exactly the target-dependent star on
every positive ray, including directions of zero target magnitude. -/
theorem physical_ray (hm : n+1 = 2 ∨ n+1 = 3) (hδ : 0 < δ) (hd : d ≠ 0) :
    ∃ rE : ℝ, 0 < rE ∧ ∀ (u : Direction (Space (n+1))) (r : ℝ), 0 < r →
      (selectedLevel δ d < cubeWeight δ d ((euclidean (n+1)).symm (r • u.val)) ↔
        r < rE * peak antipode d u ^ (2 / ((n+1 : ℝ) + 1))) := by
  let m : ℝ := n+1
  let c := amplitude m (unitBall (n+1)) (waveConstant (n+1)) δ
  let τ := selectedLevel δ d
  have hn : 0 < n := by omega
  have hm1 : 1 < m := by unfold m; exact lt_add_of_pos_left _ (by positivity)
  obtain ⟨hv,ha,_⟩ := constants_pos hm
  have hc : 0 < c := by unfold c amplitude m; positivity
  have ht : 0 < τ := (selected_identity hm hδ hd).1
  let K := (c/τ) ^ ((n : ℝ)⁻¹)
  let R := fun u => K * peak antipode d u ^ (2 / (m+1))
  let B := fun u => c * envelope antipode (dualTest m antipode d) u ^ 2
  have hK : 0 < K := by unfold K; positivity
  have hR : ∀ u, 0 ≤ R u :=
    fun u => mul_nonneg hK.le (Real.rpow_nonneg (peak_nn _ _ _) _)
  have he (u : Direction (Space (n+1))) : B u = τ * R u ^ n := by
    have hp := peak_nn antipode d u
    have heq : (exponent m - 1) * ((2 : ℕ) : ℝ) = (2 / (m+1)) * n := by
      unfold exponent m
      push_cast
      field_simp
      ring
    unfold B R K
    rw [envelope_eq hm1 antipode_involutive, mul_pow,
      Real.rpow_inv_natCast_pow (by positivity) hn.ne',
      ← Real.rpow_mul_natCast hp, ← Real.rpow_mul_natCast hp, heq]
    field_simp
  refine ⟨K,hK,?_⟩
  intro u r hr
  rw [cubeWeight, Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  exact (weight_characterization hn ht hR he u hr).1

open Beamforming.Rigidity Beamforming.Packing

def dilation (m N : ℕ) : ℝ := ((N+1 : ℕ) : ℝ) ^ ((m:ℝ)⁻¹)

/-- The physical one-sided limit theorem conditional only on periodic packing
and the subsequential density and field-power estimates. In particular no
threshold, power normalization or scale identity is an input. -/
theorem physical_shape (hm : n+1 = 2 ∨ n+1 = 3) (hk : 0 < k) (hδ : 0 < δ)
    (hc : 0 < χ) (hd : d ≠ 0)
    (hos : ∀ᵐ u ∂directions (n+1), d u * d (antipode u) = 0)
    (pack : PeriodicBound (n+1) δ (centerDensity (n+1) δ))
    {X : (N : ℕ) → Fin (N+1) → Vec (n+1)} (sep : ∀ N, Spaced δ (X N))
    (hlim : Tendsto (layoutError X d (wave k ∘ euclidean (n+1)) k δ χ)
      atTop (𝓝 (exactCoefficient d)))
    (limits : ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (t : ℕ → ℕ) (f : Vec (n+1) → ℝ), StrictMono t ∧
        VagueAlong volume (Packing.sequence (dilation (n+1)) X) (s ∘ t) f ∧ Integrable f volume ∧
        ApproxOn X d (wave k ∘ euclidean (n+1)) k δ χ (s ∘ t)
          (pairingSq (n+1 : ℕ) d) (∫ x, cubeWeight δ d x * f x))
    (φ : Vec (n+1) → ℝ) (hcφ : Continuous φ) {C : ℝ} (h : ∀ x, |φ x| ≤ C) :
    Tendsto (fun N => empirical (Packing.sequence (dilation (n+1)) X) N φ) atTop
      (𝓝 (∫ x, φ x * filled (cubeWeight δ d) (centerDensity (n+1) δ) (selectedLevel δ d) x)) := by
  obtain ⟨ht,hL,_,hp⟩ := physical_threshold hm hδ hd hos
  have hr (N : ℕ) : 0 < dilation (n+1) N := by unfold dilation; positivity
  have hs (N : ℕ) : dilation (n+1) N ^ (n+1) = ((N+1 : ℕ) : ℝ) :=
    Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero n)
  exact shape_of_optimal (Nat.succ_pos n) hk hδ hc pack sep hr hs ht hL hlim hp limits φ hcφ h

end Beamforming.Polar
end
