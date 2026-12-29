import Field
import Profile

/-! Transfer of test-power and construction estimates to the infimum.
This is a conditional part of the spacing theorem. The hypotheses below
separate field analysis from passage to limits of optimal values. -/
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace Beamforming.Asymptotic
open Profile
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def spaced (δ : ℝ) {n : ℕ} (X : Fin n → E) : Prop :=
  ∀ i j, i ≠ j → δ ≤ ‖X i - X j‖

def scale (k δ χ m : ℝ) (n : ℕ) : ℝ := χ * (n : ℝ)^(1/m) / (k*δ)^(m-1)

def scaled (g : E → V) (d : V) (k δ χ m : ℝ) (n : ℕ) : ℝ :=
  scale k δ χ m n *
    optimum χ d (spaced δ) (fun X : Fin n → E => g ∘ X)

variable {k δ χ m : ℝ} {g : E → V} {d : V}

lemma scale_pos (hk : 0 < k) (hδ : 0 < δ) (hc : 0 < χ) {n : ℕ} (hn : 0 < n) :
    0 < scale k δ χ m n := by unfold scale; positivity

/-- A single fixed test suffices for this step. The estimate is uniform
over layouts but may depend arbitrarily on the test. -/
theorem lower_from_power (hk : 0 < k) (hδ : 0 < δ) (hc : 0 < χ)
    (hex : ∀ᶠ n in atTop, ∃ X : Fin n → E, spaced δ X)
    (hbounded : atTop.IsBoundedUnder (· ≤ ·) (scaled g d k δ χ m))
    (z : V) (hz : z ≠ 0) {B : ℝ} (hB : 0 < B)
    (hscale : Tendsto (fun n => (scale k δ χ m n)⁻¹) atTop (𝓝 0))
    (hpower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ X : Fin n → E,
        spaced δ X → χ * (∑ i, power z (g (X i))) / scale k δ χ m n ≤ B + ε) :
    ‖⟪z,d⟫_ℂ‖^2 / B ≤ liminf (scaled g d k δ χ m) atTop := by
  apply le_of_forall_lt
  intro a ha
  have ht : Tendsto (fun e : ℝ => ‖⟪z,d⟫_ℂ‖^2 / (B+e+e)) (𝓝[>] 0)
      (𝓝 (‖⟪z,d⟫_ℂ‖^2 / B)) := by
    have hh : ContinuousAt (fun e : ℝ => ‖⟪z,d⟫_ℂ‖^2 / (B+e+e)) 0 :=
      continuousAt_const.div ((continuousAt_const.add continuousAt_id).add continuousAt_id)
        (by simpa using hB.ne')
    simpa using hh.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  obtain ⟨ε,haε,hε⟩ := ((ht.eventually (lt_mem_nhds ha)).and
    (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0))).exists
  change 0 < ε at hε
  have hsmall : ∀ᶠ n in atTop, ‖z‖^2 * (scale k δ χ m n)⁻¹ < ε :=
    (hscale.const_mul (‖z‖^2)).eventually (gt_mem_nhds (by simpa using hε))
  apply haε.trans_le
  apply le_liminf_of_le hbounded.isCoboundedUnder_ge
  filter_upwards [hsmall, hpower ε hε, hex, eventually_gt_atTop 0] with n hs hp he hn
  have hsc : 0 < scale k δ χ m n := scale_pos hk hδ hc hn
  unfold scaled optimum
  rw [← div_le_iff₀' hsc]
  obtain ⟨X,hX⟩ := he
  refine le_csInf ⟨_, X,hX,0,rfl⟩ ?_
  rintro _ ⟨Y,hY,b,rfl⟩
  have hy := hp Y hY
  have htest := dual_bound hc d z hz (g ∘ Y) b le_rfl
  refine le_trans ?_ htest
  rw [div_div]
  apply div_le_div_of_nonneg_left (sq_nonneg _)
  · have := norm_pos_iff.mpr hz
    unfold power
    positivity
  · have h' := (div_le_iff₀ hsc).mp hy
    rw [← div_eq_mul_inv] at hs
    have h'' := (div_lt_iff₀ hsc).mp hs
    simp only [Function.comp_apply]
    linarith only [h',h'']

/-- A candidate family for a single radial profile has separately controlled
mean-field residual and drive power. Both estimates use the same positions. -/
def Construction (g : E → V) (d : V) (k δ χ m C v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ (X : Fin n → E) (a : Fin n → ℂ),
    spaced δ X ∧ scale k δ χ m n * ‖field (g ∘ X) a - d‖^2 ≤ ε ∧
    scale k δ χ m n * ((∑ i, ‖a i‖^2) / χ) ≤ C*v+ε

theorem upper_from_design (hk : 0 < k) (hδ : 0 < δ) (hc : 0 < χ)
    {C v : ℝ} (hdesign : Construction g d k δ χ m C v) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 0 ≤ scaled g d k δ χ m n ∧
      scaled g d k δ χ m n ≤ C*v+ε := by
  intro ε hε
  filter_upwards [hdesign (ε/2) (half_pos hε), eventually_gt_atTop 0] with n hd hn
  obtain ⟨X,a,hX,ha,hb⟩ := hd
  have hsc : 0 < scale k δ χ m n := scale_pos hk hδ hc hn
  let S := attainable χ d (spaced δ) (fun Y : Fin n → E => g ∘ Y)
  have hw : error χ d (g ∘ X) a ∈ S := ⟨X,hX,a,rfl⟩
  have hl : ∀ x ∈ S, 0 ≤ x := by
    rintro _ ⟨Y,_,b,rfl⟩
    exact error_nonneg hc _ _ _
  refine ⟨mul_nonneg hsc.le (le_csInf ⟨_,hw⟩ hl), ?_⟩
  have hup := mul_le_mul_of_nonneg_left (csInf_le ⟨0,hl⟩ hw) hsc.le
  apply hup.trans
  unfold error
  rw [mul_add]
  linarith only [ha,hb]

/-- Infimizing over radial profiles. It suffices to have constructions for
the values in the measurable profile problem, to arbitrary precision. -/
theorem upper_from_profiles {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : Ω → Ω} {target : Ω → ℂ} (hd : MemLp target 2 μ)
    (hA : MeasurePreserving A μ μ) (hm : 0 < m)
    (hk : 0 < k) (hδ : 0 < δ) (hc : 0 < χ) {C : ℝ} (hC : 0 < C)
    (hdesign : ∀ v ∈ values μ m (rms A target), Construction g d k δ χ m C v) :
    atTop.IsBoundedUnder (· ≥ ·) (scaled g d k δ χ m) ∧
    atTop.IsBoundedUnder (· ≤ ·) (scaled g d k δ χ m) ∧
    limsup (scaled g d k δ χ m) atTop ≤ upper μ A target m C := by
  have hl := profile_infimum hd hA hm
  obtain ⟨v,hv⟩ := hl.nonempty
  have h := upper_from_design hk hδ hc (hdesign v hv) 1 one_pos
  have hbelow : atTop.IsBoundedUnder (· ≥ ·) (scaled g d k δ χ m) :=
    ⟨0, h.mono fun _ hn => hn.1⟩
  refine ⟨hbelow, ⟨C*v+1, h.mono fun _ hn => hn.2⟩, ?_⟩
  unfold upper
  rw [← div_le_iff₀' hC]
  apply hl.2
  intro w hw
  rw [div_le_iff₀' hC]
  apply le_of_forall_pos_le_add
  intro ε hε
  exact limsup_le_of_le hbelow.isCoboundedUnder_le
    ((upper_from_design hk hδ hc (hdesign w hw) ε hε).mono fun _ hn => hn.2)

end
end Beamforming.Asymptotic
