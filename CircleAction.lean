import CircleEnergy

/-!
# From a finite grid of physical fields to the angular integral operator

The expansion of K converts a weighted sum of planar responses into a
kernel integral. Equality of the resulting squared errors is in L² for
an arbitrary probability law on real azimuth angles.
-/

namespace Beamforming.Circle
noncomputable section
open MeasureTheory Angular
open scoped InnerProductSpace ComplexConjugate

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℕ} {q : ℝ}

private theorem grid_sum_ae (a : Grid M → ℂ) (s : Finset (Grid M)) :
    ⇑(∑ i ∈ s, a i • planarL2 μ q (site q i)) =ᵐ[μ]
      fun u => ∑ i ∈ s, a i * planar q (site q i) u := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (a i • planarL2 μ q (site q i))
        (∑ j ∈ t, a j • planarL2 μ q (site q j)),
      Lp.coeFn_smul (a i) (planarL2 μ q (site q i)),
      (planar_mem μ q (site q i)).coeFn_toLp, ih] with u hu hs hg ht
    rw [hu, Pi.add_apply, hs, Pi.smul_apply, ht, smul_eq_mul]
    unfold planarL2
    rw [hg]

/-- The response of the weighted grid, written as a pointwise kernel integral. -/
theorem action_integral (hq : 0 < q) (f : ℝ → ℂ) (hf : MemLp f 2 μ) (u : ℝ) :
    (∑ i, weights M q (hf.toLp f) i * planar q (site q i) u) =
      ∫ v, (K M u v : ℂ) * f v ∂μ := by
  let c (i : Grid M) := (coeff i : ℂ) * planar q (site q i) u
  let g (i : Grid M) (v : ℝ) :=
    ⟪planarL2 μ q (site q i) v, hf.toLp f v⟫_ℂ
  have hg (i : Grid M) : Integrable (fun v => c i * g i v) μ :=
    (L2.integrable_inner (𝕜 := ℂ) (planarL2 μ q (site q i)) (hf.toLp f)).const_mul _
  calc
    _ = ∑ i, ∫ v, c i * g i v ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      refine Eq.trans ?_ (integral_const_mul (μ := μ) (c i) (g i)).symm
      rw [weights, L2.inner_def]
      change (coeff i : ℂ) * (∫ v, g i v ∂μ) * planar q (site q i) u =
        c i * (∫ v, g i v ∂μ)
      unfold c
      ring
    _ = ∫ v, ∑ i, c i * g i v ∂μ := (integral_finset_sum _ (fun i _ => hg i)).symm
    _ = _ := by
      apply integral_congr_ae
      have hrep : ∀ᵐ v ∂μ, ∀ i : Grid M, planarL2 μ q (site q i) v = planar q (site q i) v :=
        ae_all_iff.mpr (fun i => (planar_mem μ q (site q i)).coeFn_toLp)
      filter_upwards [hrep, hf.coeFn_toLp] with v hv hv'
      rw [expansion M hq u v, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold g c
      rw [hv i, hv', RCLike.inner_apply]
      ring

theorem action_norm (hq : 0 < q) (f d : ℝ → ℂ) (hf : MemLp f 2 μ) (hd : MemLp d 2 μ) :
    ‖(∑ i, weights M q (hf.toLp f) i • planarL2 μ q (site q i)) - hd.toLp d‖^2 =
      ∫ u, ‖(∫ v, (K M u v : ℂ) * f v ∂μ) - d u‖^2 ∂μ := by
  rw [BeamNoise.norm_sq_L2]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub
      (∑ i, weights M q (hf.toLp f) i • planarL2 μ q (site q i)) (hd.toLp d),
    grid_sum_ae (μ := μ) (q := q) (weights M q (hf.toLp f)) Finset.univ,
    hd.coeFn_toLp] with u hu hs hd'
  rw [hu, Pi.sub_apply, hs, hd', action_integral hq f hf u]

end
end Beamforming.Circle
