import KeplerBridgeCount

/-!
# Turning a Euclidean counting bound into the periodic packing input

The last theorem takes the precise Flyspeck-style counting statement as
an explicit argument. Its use avoids introducing any axiom or dependency
on a second Lean toolchain.
-/

namespace Beamforming.Packing
noncomputable section
open MeasureTheory Set Metric Filter Real
open scoped Topology

/-- A bounded shift of the observation radius and a term of one order
lower do not affect the leading density. -/
private theorem leading_coeff (n : ℕ) {A B c t P : ℝ}
    (hb : ∀ r : ℝ, 1 ≤ r →
      A*r^(n+1) ≤ (B*(r+t)^(n+1) + c*(r+t)^n) * P) :
    A ≤ B * P := by
  have ht : Tendsto (fun r : ℝ => t / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hc : Tendsto (fun r : ℝ => c / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht' : Tendsto (fun r : ℝ => 1 + t / r) atTop (𝓝 1) := by
    simpa only [add_zero] using ht.const_add 1
  have hlim : Tendsto
      (fun r : ℝ => (B * (1 + t / r)^(n+1) + c / r * (1 + t / r)^n) * P)
      atTop (𝓝 (B * P)) := by
    simpa only [one_pow, mul_one, zero_mul, add_zero] using
      (((ht'.pow (n+1)).const_mul B).add (hc.mul (ht'.pow n))).mul_const P
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr' : 0 < r := by linarith
  have he : 1 + t/r = (r+t)/r := by field_simp
  rw [he, div_pow, div_pow]
  refine le_trans ((le_div_iff₀ (pow_pos hr' (n+1))).mpr (hb r hr)) ?_
  apply le_of_eq
  rw [pow_succ r n]
  field_simp

/-- An upper estimate on counts in large balls implies the exact upper
estimate on a cubical period. The finiteness premise below is proved
from separation before the count is applied. -/
theorem periodic_of_count (n : ℕ) {δ B v : ℝ} (hδ : 0 < δ) (hv : 0 < v)
    (hvol : ∀ r : ℝ, 1 ≤ r →
      (volume (ball (0 : Euclid (n+1)) r)).toReal = r^(n+1) * v)
    (count : ∀ V : Set (Euclid (n+1)),
      (∀ u ∈ V, ∀ w ∈ V, dist u w < δ → u = w) →
      (∀ r : ℝ, (V ∩ ball 0 r).Finite) →
      ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
        ((V ∩ ball 0 r).ncard : ℝ) ≤ B * r^(n+1) + c * r^n) :
    PeriodicBound (n+1) δ (B / v) := by
  intro I inst L X hL hs
  let F := euclideanCopies L X
  have hsep : ∀ u w, dist (F u) (F w) < δ → u = w := euclidean_separation hδ hs
  have hs' : ∀ u ∈ range F, ∀ w ∈ range F, dist u w < δ → u = w := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    exact congrArg F (hsep x y h)
  have hf (r : ℝ) : (range F ∩ ball 0 r).Finite := by
    refine ((finite_inside hδ hsep r).image F).subset ?_
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,hx,rfl⟩
  obtain ⟨c,hc⟩ := count (range F) hs' hf
  let t := ((n+1 : ℕ) : ℝ)*L
  have hb (r : ℝ) (hr : 1 ≤ r) :
      ((Fintype.card I : ℝ)*v) * r^(n+1) ≤
      (B * (r+t)^(n+1) + c * (r+t)^n) * L^(n+1) := by
    have hlow := periodic_cover_bound hL hδ hs r
    rw [hvol r hr] at hlow
    have ht : 0 ≤ t := by unfold t; positivity
    have hu := mul_le_mul_of_nonneg_right (hc (r+t) (by linarith)) (pow_nonneg hL.le (n+1))
    exact (show ((Fintype.card I : ℝ)*v) * r^(n+1) =
        (Fintype.card I : ℝ) * (r^(n+1)*v) by ring).trans_le (hlow.trans hu)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hv).mpr (leading_coeff n hb)

/-- Homogeneity of the density bound under uniform scaling of all copies. -/
theorem periodic_rescale {m : ℕ} {δ s ν : ℝ} (hd : 0 < δ) (hs : 0 < s)
    (hp : PeriodicBound m s ν) : PeriodicBound m δ (ν * (s / δ)^m) := by
  intro I inst L X hL hsp
  let a := s / δ
  have ha : 0 < a := div_pos hs hd
  let Y : I → Vec m := fun i j => a * X i j
  have hy : Spaced s (copies (a*L) Y) := by
    intro u w hne
    have he : sqDist (copies (a*L) Y u) (copies (a*L) Y w) =
        a^2 * sqDist (copies L X u) (copies L X w) := by
      unfold sqDist copies Y
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    have hb := mul_le_mul_of_nonneg_left (hsp u w hne) (sq_nonneg a)
    rw [← mul_pow, show a * δ = s by exact div_mul_cancel₀ s hd.ne'] at hb
    exact hb
  have hb := hp I (a*L) Y (mul_pos ha hL) hy
  rw [mul_pow, ← mul_assoc] at hb
  exact hb

/-- Convert the precise Kepler counting statement to center density for
the original spacing. No theorem about packings is assumed beyond the
displayed counting statement. -/
theorem periodicBound_three {δ : ℝ} (hδ : 0 < δ)
    (kepler : ∀ V : Set (EuclideanSpace ℝ (Fin 3)),
      (∀ u ∈ V, ∀ v ∈ V, dist u v < 2 → u = v) →
      ∃ c : ℝ, ∀ r : ℝ, 1 ≤ r →
        ((V ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r).ncard : ℝ) ≤
          Real.pi * r ^ 3 / Real.sqrt 18 + c * r ^ 2) :
    PeriodicBound 3 δ (Real.sqrt 2 / δ^3) := by
  have h2 : PeriodicBound 3 2 ((π / √18) / (π * 4 / 3)) := by
    refine periodic_of_count 2 (by norm_num) (by positivity) ?_ ?_
    · intro r hr
      rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ r), ENNReal.toReal_ofReal (by positivity)]
    · intro V hV _
      obtain ⟨c,hc⟩ := kepler V hV
      refine ⟨c, fun r hr => (hc r hr).trans_eq ?_⟩
      ring
  have he : (π / √18) / (π * 4 / 3) * (2 / δ)^3 = √2 / δ^3 := by
    have hroot : √18 = 3*√2 := by
      rw [show (18:ℝ) = 3^2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [hroot]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [← he]
  exact periodic_rescale hδ (by norm_num) h2

end
end Beamforming.Packing
