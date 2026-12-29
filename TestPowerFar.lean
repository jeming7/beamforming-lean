import TestPowerCut

/-!
# One far-field estimate implies all the comparison hypotheses

Work in the norm used for the cubical packing coordinates. Homogeneity
and continuity away from zero bound the envelope on its unit sphere.
Boundedness of the actual power deals with the remaining physical ball.
-/
open Filter Topology Metric
namespace Beamforming.Packing
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P W : E → ℝ} {m : ℕ}

/-- Uniform at infinity with an arbitrarily small leading-coefficient error. -/
def FarEstimate (m : ℕ) (P W : E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ x, D ≤ ‖x‖ → P x ≤ W x + ε / ‖x‖^(m-1)

theorem FarEstimate.annular (h : FarEstimate m P W)
    (hom : ∀ x (t : ℝ), 0 < t → W (t⁻¹ • x) = t^(m-1) * W x) :
    AnnularEstimate m P W := by
  intro a b ε ha _ hε
  obtain ⟨D,hD,hd⟩ := h (ε*a^(m-1)) (by positivity)
  filter_upwards [eventually_ge_atTop (D/a)] with t ht
  have hdt := (div_le_iff₀' ha).mp ht
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  intro x hx _
  rw [hom x t ht']
  have hx' : 0 < ‖x‖ := hD.trans_le (hdt.trans hx)
  apply le_trans (mul_le_mul_of_nonneg_left (hd x (hdt.trans hx)) (pow_nonneg ht'.le _))
  rw [mul_add]
  apply add_le_add_right
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < ‖x‖^(m-1))]
  have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx (m-1)) hε.le
  rw [mul_pow] at hpow
  linarith only [hpow]

theorem FarEstimate.decay [ProperSpace E] (h : FarEstimate m P W)
    {C : ℝ} (hp : ∀ x, P x ≤ C) (hc : ∀ x, x ≠ 0 → ContinuousAt W x)
    (hom : ∀ x (t : ℝ), 0 < t → W (t⁻¹ • x) = t^(m-1) * W x) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ x, P x ≤ C' / (1 + ‖x‖)^(m-1) := by
  obtain ⟨D,hD,hd⟩ := h 1 one_pos
  have hw : ContinuousOn W (sphere 0 1) := by
    intro x hx
    have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    exact (hc x (norm_ne_zero_iff.mp (by rw [hx']; exact one_ne_zero))).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_sphere (0:E) 1).exists_bound_of_continuousOn hw
  let L := max 1 D
  have hL : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  let C' := |C| * (1+L)^(m-1) + (|B|+1)*2^(m-1)
  refine ⟨C', by unfold C'; positivity, ?_⟩
  intro x
  by_cases hx : ‖x‖ ≤ L
  · apply (le_div_iff₀ (by positivity : 0 < (1+‖x‖)^(m-1))).mpr
    refine le_trans (mul_le_mul ((hp x).trans (le_abs_self _))
      (pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖x‖) (add_le_add_right hx 1) (m-1))
      (by positivity) (abs_nonneg _)) ?_
    exact le_add_of_nonneg_right (by positivity)
  · have hl : L ≤ ‖x‖ := le_of_not_ge hx
    have hx' := hL.trans_le hl
    have hb := hB (‖x‖⁻¹ • x) (mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hx'.ne']))
    rw [hom x ‖x‖ hx', Real.norm_eq_abs] at hb
    have hbound : W x ≤ |B| / ‖x‖^(m-1) :=
      (le_div_iff₀' (by positivity)).mpr ((le_abs_self _).trans (hb.trans (le_abs_self _)))
    calc
      _ ≤ W x + 1 / ‖x‖^(m-1) := hd x ((le_max_right _ _).trans hl)
      _ ≤ |B| / ‖x‖^(m-1) + 1 / ‖x‖^(m-1) := add_le_add_left hbound _
      _ = ((|B|+1) * 2^(m-1)) / (2*‖x‖)^(m-1) := by
        rw [← add_div, mul_pow, mul_comm (|B|+1), mul_div_mul_left _ _ (by positivity)]
      _ ≤ ((|B|+1) * 2^(m-1)) / (1+‖x‖)^(m-1) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ (by positivity)
          (by linarith only [(le_max_left 1 D).trans hl] : 1+‖x‖ ≤ 2*‖x‖) _
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end
end Beamforming.Packing
