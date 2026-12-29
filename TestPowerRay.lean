import TestPowerPolar

/-!
# A physical radial sufficient condition for the polynomial estimate

The directional estimate uses the Euclidean radius throughout. Passing to
product coordinates only weakens its small remainder. Both the radius and
the direction in the leading term are unchanged.
-/

open Beamforming.Packing Beamforming.Profile
namespace Beamforming.Polar
noncomputable section

theorem polynomial_far_of_rays {n : ℕ} {k δ : ℝ}
    (h : ∀ p : polynomials (n+1), polyField p ≠ 0 → ∀ ε : ℝ, 0 < ε →
      ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, D ≤ r → ∀ u : Direction (Space (n+1)),
        (k*δ*r)^n * power (polyField p) (wave k (r • u.val)) ≤
        amplitude (n+1 : ℕ) (unitBall (n+1)) (waveConstant (n+1)) δ *
          envelope antipode p.val u ^ 2 + ε) :
    PolynomialFar n k δ := by
  intro p hp ε hε
  obtain ⟨D,hD,hb⟩ := h p hp ε hε
  refine ⟨D,hD,?_⟩
  intro x hx
  let y := euclidean (n+1) x
  have hn : ‖x‖ ≤ ‖y‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2
    (fun i => PiLp.norm_apply_le y i)
  have hy : 0 < ‖y‖ := hD.trans_le (hx.trans hn)
  let u : Direction (Space (n+1)) :=
    ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy), inv_mul_cancel₀ hy.ne'])⟩
  have hu : ‖y‖ • u.val = y := smul_inv_smul₀ hy.ne' y
  have h₀ := hb ‖y‖ (hx.trans hn) u
  have hw : polyWeight δ p x =
      amplitude (n+1 : ℕ) (unitBall (n+1)) (waveConstant (n+1)) δ *
        envelope antipode p.val u ^ 2 / ‖y‖^n := by
    unfold polyWeight spatialWeight
    rw [Function.comp_apply, show euclidean (n+1) x = ‖y‖ • u.val from hu.symm, weight_ray _ _ _ hy]
  have hx' := hD.trans_le hx
  simp only [testPower, Function.comp_apply, Nat.cast_succ, add_sub_cancel_right, Real.rpow_natCast,
    hw, Nat.add_sub_cancel]
  refine le_trans ?_ (add_le_add_right (div_le_div_of_nonneg_left hε.le
    (pow_pos hx' n) (pow_le_pow_left₀ hx'.le hn n)) _)
  rw [← add_div, le_div_iff₀ (pow_pos hy n)]
  rw [hu, mul_pow, Nat.cast_succ] at h₀
  change (k*δ)^n * power (polyField p) (wave k y) * ‖y‖^n ≤ _
  rw [mul_right_comm]
  exact h₀

end
end Beamforming.Polar
