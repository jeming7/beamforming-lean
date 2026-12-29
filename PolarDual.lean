import PolarIntegral

/-! The actual spherical test, the threshold and the normalization identity. -/

open MeasureTheory
open scoped ComplexConjugate
open Beamforming.Rigidity Beamforming.Profile
noncomputable section
namespace Beamforming.Polar

variable {m a β δ V I : ℝ}

/-- Spatial amplitude including the factor from scaling the field objective. -/
def amplitude (m V a δ : ℝ) : ℝ := a * δ ^ (m-1) / (m * V)

def density (m β δ : ℝ) : ℝ := β * δ ^ (-m)

/-- Polar power at the selected level is the spatial constant times the angular norm. -/
lemma cutoff_power (hm : 1 < m) (hV : 0 < V) (hβ : 0 < β) (hδ : 0 < δ) (hI : 0 ≤ I) :
    m * cutoff m (amplitude m V a δ) (density m β δ) V I =
      spatial m V a β δ * I ^ (2 / dualExp m) := by
  have hm0 : 0 < m := by linarith
  have he : 2 / dualExp m = 1 - 1 / m := by
    have h : 0 < m-1 := by linarith
    unfold dualExp
    field_simp
  rw [he, cutoff, amplitude, density, spatial,
    Real.mul_rpow (by positivity : 0 ≤ β * δ ^ (-m) * V) hI]
  ring

lemma pairing_identity (hm : 1 < m) (hV : 0 < V) (ha : 0 < a) (hβ : 0 < β)
    (hδ : 0 < δ) (hI : 0 < I) :
    (I / 2)^2 = (coefficient m V a β / 2 * I ^ (2 / exponent m)) *
      (m * cutoff m (amplitude m V a δ) (density m β δ) V I) := by
  have hm0 : 0 < m := by linarith
  have hq : 2 / dualExp m = 1 - 1 / m := by
    have h : 0 < m-1 := by linarith
    unfold dualExp
    field_simp
  have he : I ^ (2 / exponent m) * I ^ (2 / dualExp m) = I^2 := by
    rw [← Real.rpow_add hI, exponent_two_div hm0, hq,
      show 1 + 1/m + (1 - 1/m) = 2 by ring, Real.rpow_two]
  rw [cutoff_power hm hV hβ hδ hI.le]
  calc
    _ = 2 * coefficient m V a β * spatial m V a β δ *
        (I ^ (2 / exponent m) * I ^ (2 / dualExp m)) / 4 := by
          rw [normalization hm0 hV ha hβ hδ, he]
          ring
    _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {d : Lp ℂ 2 (angular μ)}

lemma peak_moment_pos (hm : 0 < m) (hd : d ≠ 0) :
    0 < ∫ u, peak antipode d u ^ exponent m ∂angular μ := by
  have hnn : 0 ≤ (fun u => peak antipode d u ^ exponent m) :=
    fun u => Real.rpow_nonneg (peak_nn _ _ _) _
  refine (integral_nonneg hnn).lt_of_ne ?_
  intro hz
  have hzero := (integral_eq_zero_iff_of_nonneg hnn
    (profile_int (Lp.memLp d) (antipode_preserving μ) hm).1).mp hz.symm
  apply hd
  apply Lp.ext
  filter_upwards [hzero, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := angular μ)] with u hu h0
  rw [h0]
  apply norm_eq_zero.mp
  exact le_antisymm ((le_max_left _ _).trans_eq
    ((Real.rpow_eq_zero (peak_nn antipode d u) (exponent_pos hm).ne').mp hu)) (norm_nonneg _)

def moment (m : ℝ) (d : Lp ℂ 2 (angular μ)) : ℝ :=
  ∫ u, peak antipode d u ^ exponent m ∂angular μ

def level (m a β δ : ℝ) (d : Lp ℂ 2 (angular μ)) : ℝ :=
  cutoff m (amplitude m (ballVolume μ) a δ) (density m β δ) (ballVolume μ) (moment m d)

def selectedWeight (n : ℕ) (a δ : ℝ) (d : Lp ℂ 2 (angular μ)) : E → ℝ :=
  weight n (fun u => amplitude (n+1 : ℝ) (ballVolume μ) a δ *
    envelope antipode (dualTest (n+1 : ℝ) antipode d) u ^ 2)

def pairingSq (m : ℝ) (d : Lp ℂ 2 (angular μ)) : ℝ :=
  ‖∫ u, conj (dualTest m antipode d u) * d u ∂angular μ‖ ^ 2

/-- For a nonzero L² target, the selected test supplies all threshold data,
including positivity and the exact pairing identity for the lower coefficient. -/
theorem selected_threshold {n : ℕ} (hdim : Module.finrank ℝ E = n+1) (hn : 0 < n)
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (hd : d ≠ 0) :
    let m := (n+1 : ℝ)
    let L := lower (angular μ) antipode d m (coefficient m (ballVolume μ) a β)
    let τ := level m a β δ d
    let W := selectedWeight n a δ d
    let ν := density m β δ
    Threshold μ W ν τ ∧
      (∫ x, W x * filled W ν τ x ∂μ) = m * τ ∧ 0 < L ∧
      pairingSq m d = L * (m * τ) := by
  let m := (n+1 : ℝ)
  let Z := envelope antipode (dualTest m antipode d)
  have hm : 1 < m := by unfold m; exact lt_add_of_pos_left _ (by positivity)
  have hm0 : 0 < m := by linarith
  have hA := antipode_preserving μ
  have hV := ballVolume_pos μ
  have hc : 0 < amplitude m (ballVolume μ) a δ := by unfold amplitude; positivity
  have hν : 0 < density m β δ := by unfold density; positivity
  have hi : 0 < moment m d := peak_moment_pos hm0 hd
  have hmZ : Measurable Z := by
    have h := (Lp.stronglyMeasurable d).measurable
    have he : Z = fun u => peak antipode d u ^ (exponent m - 1) :=
      funext (envelope_eq hm antipode_involutive)
    rw [he]
    exact (h.norm.max (h.comp hA.measurable).norm).pow_const _
  have hZ (u : Direction E) : 0 ≤ Z u := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have he : (fun u => Z u ^ dualExp m) = fun u => peak antipode d u ^ exponent m :=
    funext (envelope_moment hm antipode_involutive)
  have hZi : Integrable (fun u => Z u ^ dualExp m) (angular μ) := by
    rw [he]
    exact (profile_int (Lp.memLp d) hA hm0).1
  have hZm : (∫ u, Z u ^ dualExp m ∂angular μ) = moment m d := by
    rw [he]; rfl
  have ht := homogeneous_threshold hdim hn hc hν hmZ hZ hZi (hZm.symm ▸ hi)
  change Threshold μ (selectedWeight n a δ d) (density m β δ) (level m a β δ d) ∧ _
  dsimp only at ht
  rw [hZm] at ht
  refine ⟨ht.1, ht.2, ?_, ?_⟩
  · change 0 < coefficient m (ballVolume μ) a β / 2 * moment m d ^ (2 / exponent m)
    unfold coefficient
    positivity
  · change pairingSq m d = _
    rw [pairingSq, dual_pairing hm (Lp.memLp d) hA antipode_involutive]
    exact pairing_identity hm hV ha hβ hδ hi

/-- In the one-sided case the saturated coefficient is the exact angular value. -/
theorem one_sided_threshold {n : ℕ} (hdim : Module.finrank ℝ E = n+1) (hn : 0 < n)
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (hd : d ≠ 0)
    (hos : ∀ᵐ u ∂angular μ, d u * d (antipode u) = 0) :
    let m := (n+1 : ℝ)
    let L := exactValue (angular μ) d m (coefficient m (ballVolume μ) a β)
    let τ := level m a β δ d
    let W := selectedWeight n a δ d
    let ν := density m β δ
    Threshold μ W ν τ ∧
      (∫ x, W x * filled W ν τ x ∂μ) = m * τ ∧ 0 < L ∧
      pairingSq m d = L * (∫ x, W x * filled W ν τ x ∂μ) := by
  have hl := (one_sided (Lp.memLp d) (antipode_preserving μ)
    (by positivity : 0 < (n+1 : ℝ)) hos (coefficient (n+1 : ℝ) (ballVolume μ) a β)).1
  obtain ⟨ht,hp,hpos,he⟩ := selected_threshold hdim hn ha hβ hδ hd
  dsimp only
  rw [← hl, hp]
  exact ⟨ht,rfl,hpos,he⟩

end Beamforming.Polar
end
