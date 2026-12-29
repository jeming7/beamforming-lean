import CompactVague
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Absolute continuity of vague limits

The open-cube estimate extends to closed cubes by shrinking the outer
radius. Besicovitch's covering theorem transfers the same bound to all
sets. The Radon–Nikodym derivative is then an integrable scalar density.
-/

open Filter Topology MeasureTheory
open scoped NNReal ENNReal
open Beamforming.Rigidity
namespace Beamforming.Packing
noncomputable section

variable {m : ℕ} {δ ν : ℝ}

/-- In the sup metric closed balls are cubes. Applying the Vitali covering
theorem for the limiting measure itself rules out a singular component. -/
theorem measure_cap_of_cubes {η : Measure (Vec m)} [IsFiniteMeasure η] (hν : 0 < ν)
    (cap : ∀ x : Vec m, ∀ t : ℝ, 0 < t → η.real (Metric.ball x t) ≤ ν * (2*t)^m) :
    η ≤ Real.toNNReal ν • (volume : Measure (Vec m)) := by
  let c := Real.toNNReal ν
  have bound (x : Vec m) (t : ℝ) (ht : 0 < t) :
      η.real (Metric.closedBall x t) ≤ ν * (2*t)^m := by
    have hc : Continuous (fun u : ℝ => ν * (2*u)^m) := by fun_prop
    refine ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi t) (x := t)) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : t < u := hu
    exact (measureReal_mono (Metric.closedBall_subset_ball hu')).trans
      (cap x u (ht.trans hu'))
  have compare (x : Vec m) (t : ℝ) (ht : 0 < t) :
      η (Metric.closedBall x t) ≤ (c • (volume : Measure (Vec m))) (Metric.closedBall x t) := by
    have hh := ENNReal.ofReal_le_ofReal (bound x t ht)
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_mul hν.le] at hh
    rw [Measure.coe_nnreal_smul_apply, Real.volume_pi_closedBall x ht.le, Fintype.card_fin,
      ENNReal.coe_nnreal_eq, show (c : ℝ) = ν by exact Real.coe_toNNReal _ hν.le]
    exact hh
  intro s
  apply (Besicovitch.vitaliFamily η).measure_le_of_frequently_le
    (c • (volume : Measure (Vec m))) Measure.AbsolutelyContinuous.rfl
  intro x _
  apply (Besicovitch.tendsto_filterAt η x).frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact compare x t ht

/-- Transfer convergence against the limit measure to convergence against
its density with respect to Lebesgue measure. -/
theorem vague_density {Y : (n : ℕ) → Fin (n+1) → Vec m} {k : ℕ → ℕ}
    {η : Measure (Vec m)} [IsFiniteMeasure η] (hac : η ≪ volume)
    (v : VagueAlong η Y k (fun _ => 1)) :
    VagueAlong volume Y k (fun x => (η.rnDeriv volume x).toReal) := by
  intro φ hφ hs
  have he := integral_withDensity_eq_integral_toReal_smul
    (Measure.measurable_rnDeriv η volume) (Measure.rnDeriv_lt_top η volume) φ
  rw [Measure.withDensity_rnDeriv_eq η volume hac] at he
  have ht := v φ hφ hs
  simp only [mul_one, he, smul_eq_mul] at ht
  simpa only [mul_comm] using ht

/-- Every subsequence of the rescaled spaced arrays has a further vague
subsequence whose density is integrable, lies between zero and the
packing density almost everywhere, and has mass at most one. -/
theorem subsequence_density
    (pack : PeriodicBound m δ ν) (hd : 0 < δ) (hν : 0 < ν)
    {X : (n : ℕ) → Fin (n+1) → Vec m} (sep : ∀ n, Spaced δ (X n))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (scale : ∀ n, (r n)^m = ((n+1 : ℕ) : ℝ))
    (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ (t : ℕ → ℕ) (f : Vec m → ℝ), StrictMono t ∧
      VagueAlong volume (sequence r X) (s ∘ t) f ∧ Admissible volume ν f := by
  obtain ⟨t,η,ht,hfin,v⟩ := subsequence_vague (sequence r X) s
  letI : IsFiniteMeasure η := hfin
  have bound (x : Vec m) (u : ℝ) (hu : 0 < u) :
      η.real (Metric.ball x u) ≤ ν * (2*u)^m := by
    have h := cube_cap pack hd sep hr scale (hs.comp ht)
      (integrable_const (μ := η) (1:ℝ)) v x (mul_pos zero_lt_two hu)
    simpa only [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0),
      setIntegral_one_eq_measureReal] using h
  have hac : η ≪ volume :=
    (measure_cap_of_cubes hν bound).absolutelyContinuous.trans (.smul_left .rfl _)
  have vf := vague_density hac v
  exact ⟨t, _, ht, vf, admissible pack hd sep hr scale (hs.comp ht)
    Measure.integrable_toReal_rnDeriv vf⟩

end
end Beamforming.Packing
