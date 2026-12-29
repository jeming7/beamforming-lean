import KeplerBridge
import PlanarCapCells

/-! The planar circular-cap count yields the sharp periodic number density.
The map to the complex plane preserves the Euclidean norm and distance. -/

namespace Beamforming.Packing
noncomputable section
open MeasureTheory Set Metric Real

private def complexPoint (x : Euclid 2) : ℂ := ⟨x 0,x 1⟩

private theorem complex_distance (x y : Euclid 2) :
    ‖complexPoint x - complexPoint y‖ = dist x y := by
  apply (sq_eq_sq₀ (norm_nonneg _) dist_nonneg).mp
  rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Complex.sub_re, Complex.sub_im, complexPoint, Real.dist_eq, sq_abs]
  simp only [sq]

private theorem complex_norm (x : Euclid 2) : ‖complexPoint x‖ = ‖x‖ := by
  have hz : complexPoint 0 = 0 := rfl
  simpa only [hz, sub_zero, dist_zero_right] using complex_distance x 0

/-- The precise planar packing estimate at any positive spacing. -/
theorem periodicBound_two {δ : ℝ} (hδ : 0 < δ) :
    PeriodicBound 2 δ (2 / (Real.sqrt 3 * δ^2)) := by
  let A := √3 / 2 * δ^2
  let t := δ / √3
  have hA : 0 < A := by unfold A; positivity
  have he : π / A / π = 2 / (Real.sqrt 3 * δ^2) := by
    unfold A
    field_simp
  rw [← he]
  refine periodic_of_count 1 hδ pi_pos ?_ ?_
  · intro r hr
    rw [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ r), ENNReal.toReal_ofReal pi_pos.le]
  intro V hsep hfin
  refine ⟨π * (2*t+t^2) / A, ?_⟩
  intro r hr
  let S := V ∩ ball (0 : Euclid 2) r
  letI : Fintype S := (hfin r).fintype
  let X (i : S) := complexPoint i.val
  have hs (i j : S) (hij : i ≠ j) : δ ≤ ‖X j - X i‖ := by
    unfold X
    rw [complex_distance]
    exact le_of_not_gt (fun h => hij (Subtype.ext
      (hsep j.val j.property.1 i.val i.property.1 h).symm))
  have hin (i : S) : ‖X i‖ < r := by
    unfold X
    rw [complex_norm, ← dist_zero_right]
    exact mem_ball.mp i.property.2
  have count := Beamforming.PlanarCap.count hδ (by linarith : 0 ≤ r) X hs hin
  have hcard : S.ncard = Fintype.card S := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  change (S.ncard : ℝ) ≤ (π / A) * r^2 + π * (2*t+t^2) / A * r^1
  rw [hcard, pow_one, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hA]
  apply count.trans
  change π * (r+t)^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg pi_pos.le (sq_nonneg t))]

end
end Beamforming.Packing
