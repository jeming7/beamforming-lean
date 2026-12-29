import Limits
import DualProfile
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Combination of the variational and limiting estimates for Theorem 1.
This module is conditional. The analytic estimates needed for the fixed
tests and the discrete constructions remain separate hypotheses. -/
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Beamforming.Asymptotic
open Profile
noncomputable section

variable {E V Ω : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → Ω} {target : Ω → ℂ}
    {k δ χ m vol a β : ℝ} {g : E → V} {d : V}

/-- A test approximation hypothesis, used *before* optimizing over z.
For each L^q angular test, use a sequence of fixed Hilbert-space tests.
Only their pairing magnitudes and test-power bounds need to converge.
The eventual layout bound can depend on j. No uniform estimate over
the approximating sequence and no limiting optimizer are assumed. -/
def PowerApproximation (μ : Measure Ω) (A : Ω → Ω) (target : Ω → ℂ)
    (g : E → V) (d : V) (k δ χ m vol a β : ℝ) : Prop :=
  ∀ z : Ω → ℂ, MemLp z (ENNReal.ofReal (dualExp m)) μ →
    ∃ (w : ℕ → V) (B : ℕ → ℝ),
      Tendsto (fun j => ‖⟪w j, d⟫_ℂ‖) atTop (𝓝 ‖∫ u, conj (z u) * target u ∂μ‖) ∧
      Tendsto B atTop (𝓝 (spatial m vol a β δ * lpSq μ (dualExp m) (envelope A z))) ∧
      ∀ j, w j ≠ 0 ∧ 0 < B j ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ X : Fin n → E,
          spaced δ X → χ * (∑ i, power (w j) (g (X i))) / scale k δ χ m n ≤ B j + ε

lemma inv_scale_limit (hm : 0 < m) (hk : 0 < k) (hδ : 0 < δ) (hc : 0 < χ) :
    Tendsto (fun n : ℕ => (scale k δ χ m n)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (scale k δ χ m) atTop atTop := by
    have hs := (tendsto_rpow_atTop (show 0 < 1 / m by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have t := Tendsto.const_mul_atTop (show 0 < χ / (k*δ)^(m-1) by positivity) hs
    simpa only [scale, Function.comp_def, div_mul_eq_mul_div] using t
  exact tendsto_inv_atTop_zero.comp h

/-- Transfer the fixed-test bound to the optimized L² target lower bound. -/
theorem scaled_lower (hm : 1 < m) (hk : 0 < k) (hδ : 0 < δ) (hc : 0 < χ)
    (hvol : 0 < vol) (ha : 0 < a) (hβ : 0 < β)
    (hd : MemLp target 2 μ) (hA : MeasurePreserving A μ μ) (hi : Function.Involutive A)
    (hex : ∀ᶠ n in atTop, ∃ X : Fin n → E, spaced δ X)
    (hbounded : atTop.IsBoundedUnder (· ≤ ·) (scaled g d k δ χ m))
    (htests : PowerApproximation μ A target g d k δ χ m vol a β) :
    lower μ A target m (coefficient m vol a β) ≤ liminf (scaled g d k δ χ m) atTop := by
  have hs := inv_scale_limit (show 0 < m by linarith) hk hδ hc
  have hnn : 0 ≤ liminf (scaled g d k δ χ m) atTop := by
    apply le_liminf_of_le hbounded.isCoboundedUnder_ge
    filter_upwards [hex, eventually_gt_atTop 0] with n hn hn0
    obtain ⟨X,hX⟩ := hn
    refine mul_nonneg (scale_pos hk hδ hc hn0).le ?_
    unfold optimum
    refine le_csInf ⟨_, X, hX, 0, rfl⟩ ?_
    rintro _ ⟨_, _, _, rfl⟩
    exact error_nonneg hc _ _ _
  refine dual_lower hm hd hA hi hvol ha hβ hδ hnn ?_
  intro z hz
  obtain ⟨w,B,hw,hB,hj⟩ := htests z hz
  rw [mul_assoc]
  refine le_of_tendsto_of_tendsto' (hw.pow 2) (hB.const_mul _) ?_
  intro j
  obtain ⟨hwj,hBj,hpj⟩ := hj j
  exact (div_le_iff₀ hBj).mp (lower_from_power hk hδ hc hex hbounded (w j) hwj hBj hs hpj)


/-- The eventual lower estimate only needs the L² hypothesis and the
test-power approximation. No upper construction or bounded scaled errors
are required. This expresses the lower liminf bound even when the liminf
is infinite, without using a real-valued liminf of an unbounded sequence. -/
theorem eventual_lower (hm : 1 < m) (hk : 0 < k) (hδ : 0 < δ) (hc : 0 < χ)
    (hvol : 0 < vol) (ha : 0 < a) (hβ : 0 < β)
    (hd : MemLp target 2 μ) (hA : MeasurePreserving A μ μ) (hi : Function.Involutive A)
    (hex : ∀ᶠ n in atTop, ∃ X : Fin n → E, spaced δ X)
    (htests : PowerApproximation μ A target g d k δ χ m vol a β)
    {r : ℝ} (hr : r < lower μ A target m (coefficient m vol a β)) :
    ∀ᶠ n in atTop, r < scaled g d k δ χ m n := by
  by_contra hbad
  have freq : ∃ᶠ n in atTop, scaled g d k δ χ m n ≤ r := by
    change ¬∀ᶠ n in atTop, ¬ scaled g d k δ χ m n ≤ r
    simpa only [not_le] using hbad
  have hr0 : 0 ≤ r := by
    obtain ⟨n, hn, ⟨X,hX⟩, hn0⟩ := (freq.and_eventually (hex.and (eventually_gt_atTop 0))).exists
    refine le_trans ?_ hn
    refine mul_nonneg (scale_pos hk hδ hc hn0).le ?_
    unfold optimum
    refine le_csInf ⟨_, X, hX, 0, rfl⟩ ?_
    rintro _ ⟨_, _, _, rfl⟩
    exact error_nonneg hc _ _ _
  have hs := inv_scale_limit (show 0 < m by linarith) hk hδ hc
  refine hr.not_ge (dual_lower hm hd hA hi hvol ha hβ hδ hr0 ?_)
  intro z hz
  obtain ⟨w,B,hw,hB,hj⟩ := htests z hz
  rw [mul_assoc]
  refine le_of_tendsto_of_tendsto' (hw.pow 2) (hB.const_mul _) ?_
  intro j
  obtain ⟨hwj,hBj,hpj⟩ := hj j
  have ht : Tendsto (fun ε : ℝ => r * (B j + ε + ε)) (𝓝[>] 0) (𝓝 (r * B j)) := by
    have hcc : ContinuousAt (fun ε : ℝ => r * (B j + ε + ε)) 0 :=
      continuousAt_const.mul ((continuousAt_const.add continuousAt_id).add continuousAt_id)
    simpa using hcc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  have hsmall : ∀ᶠ n in atTop, ‖w j‖^2 * (scale k δ χ m n)⁻¹ < ε :=
    (hs.const_mul _).eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨n,hn,hsm,hpw,⟨X,hX⟩,hn0⟩ :=
    (freq.and_eventually (hsmall.and ((hpj ε hε).and (hex.and (eventually_gt_atTop 0))))).exists
  have hsc : 0 < scale k δ χ m n := scale_pos hk hδ hc hn0
  rw [← div_le_iff₀ (by positivity : 0 < B j + ε + ε)]
  refine le_trans ?_ hn
  unfold scaled optimum
  rw [← div_le_iff₀' hsc]
  refine le_csInf ⟨_, X,hX,0,rfl⟩ ?_
  rintro _ ⟨Y,hY,b,rfl⟩
  refine le_trans ?_ (dual_bound hc d (w j) hwj (g ∘ Y) b le_rfl)
  rw [div_div]
  apply div_le_div_of_nonneg_left (sq_nonneg _)
  · have := norm_pos_iff.mpr hwj
    unfold power
    positivity
  · have hp' := (div_le_iff₀ hsc).mp (hpw Y hY)
    rw [← div_eq_mul_inv] at hsm
    have hs' := (div_lt_iff₀ hsc).mp hsm
    simp only [Function.comp_apply]
    linarith only [hp', hs']

/-- The sharp interval for scaled optimal field error, and its limiting
one-sided specialization, from the fixed-test and construction estimates.
The hypotheses quantify over tests and actual feasible designs. -/
theorem sharp_interval (hm : 1 < m) (hk : 0 < k) (hδ : 0 < δ) (hc : 0 < χ)
    (hvol : 0 < vol) (ha : 0 < a) (hβ : 0 < β)
    (hd : MemLp target 2 μ) (hA : MeasurePreserving A μ μ) (hi : Function.Involutive A)
    (htests : PowerApproximation μ A target g d k δ χ m vol a β)
    (hdesign : ∀ v ∈ values μ m (rms A target),
      Construction g d k δ χ m (coefficient m vol a β) v) :
    let C := coefficient m vol a β
    let L := scaled g d k δ χ m
    lower μ A target m C ≤ liminf L atTop ∧
    liminf L atTop ≤ limsup L atTop ∧
    limsup L atTop ≤ upper μ A target m C ∧
    upper μ A target m C ≤ 2 * lower μ A target m C ∧
    ((∀ᵐ u ∂μ, target u * target (A u) = 0) →
      Tendsto L atTop (𝓝 (exactValue μ target m C))) := by
  have hm0 : 0 < m := by linarith
  have hC : 0 < coefficient m vol a β := by unfold coefficient; positivity
  obtain ⟨hb,hu,hupper⟩ := upper_from_profiles hd hA hm0 hk hδ hc hC hdesign
  obtain ⟨v,hv⟩ := (profile_infimum hd hA hm0).nonempty
  have hex : ∀ᶠ n in atTop, ∃ X : Fin n → E, spaced δ X := by
    filter_upwards [hdesign v hv 1 one_pos] with n hn
    obtain ⟨X, _, hX, _⟩ := hn
    exact ⟨X,hX⟩
  have hl := scaled_lower hm hk hδ hc hvol ha hβ hd hA hi hex hu htests
  exact ⟨hl, liminf_le_limsup hu hb, hupper, (factor_two hd hA hm0 hC.le).2,
    fun hos => one_sided_limit hd hA hm0 hos hb hu hl hupper⟩

end
end Beamforming.Asymptotic
