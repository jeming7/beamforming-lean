import PolarDual
import Saturation
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Spherical field model and the Euclidean coordinate bridge

The packing module uses the product metric to describe cubes. The wave,
the polar integrals and the separation condition use the Euclidean norm.
No assertion about the packing density is made by defining its candidate value.
-/

open MeasureTheory Filter Set
open scoped InnerProductSpace
open Beamforming.Rigidity Beamforming.Profile Beamforming.Packing Beamforming.Asymptotic
noncomputable section
namespace Beamforming.Polar

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev euclidean (m : ℕ) : Vec m ≃ᵐ Space m := MeasurableEquiv.toLp 2 (Vec m)

lemma coordinates_preserving (m : ℕ) : MeasurePreserving (euclidean m) volume volume :=
  PiLp.volume_preserving_toLp (Fin m)

lemma coordinates_sqDist {m : ℕ} (x y : Vec m) :
    ‖euclidean m x - euclidean m y‖ ^ 2 = sqDist x y := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

lemma coordinates_spaced {m n : ℕ} {δ : ℝ} (hδ : 0 < δ) (X : Fin n → Vec m) :
    spaced δ (euclidean m ∘ X) ↔ Spaced δ X := by
  unfold spaced Spaced
  simp only [Function.comp_apply, ← coordinates_sqDist,
    pow_le_pow_iff_left₀ hδ.le (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)]

lemma pull_threshold {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {σ : Measure Y} {e : X ≃ᵐ Y} (he : MeasurePreserving e μ σ)
    {W : Y → ℝ} {ν τ : ℝ} (h : Threshold σ W ν τ) :
    Threshold μ (W ∘ e) ν τ ∧
      (∫ x, (W ∘ e) x * filled (W ∘ e) ν τ x ∂μ) =
      (∫ x, W x * filled W ν τ x ∂σ) := by
  have hw := he.integral_comp e.measurableEmbedding (fun x => W x * filled W ν τ x)
  refine ⟨⟨h.positive,h.cap,h.measurable.comp he.measurable,he.quasiMeasurePreserving.ae h.nonneg,?_,
    (he.integrable_comp h.integrable.1).mpr h.integrable,?_,
    (he.integrable_comp h.finite_power.1).mpr h.finite_power⟩,hw⟩
  · exact (he.measure_preimage
      (measurableSet_eq_fun h.measurable measurable_const).nullMeasurableSet).trans h.null_level
  · exact (he.integral_comp e.measurableEmbedding (filled W ν τ)).trans h.unit_mass

def unitBall (m : ℕ) : ℝ := ballVolume (volume : Measure (Space m))

def area (m : ℕ) : ℝ := m * unitBall m

def waveConstant (m : ℕ) : ℝ := (2 * Real.pi) ^ (m-1) / area m

def packingConstant (m : ℕ) : ℝ :=
  if m = 2 then 2 / Real.sqrt 3 else if m = 3 then Real.sqrt 2 else 0

lemma physical_constants_two :
    unitBall 2 = Real.pi ∧ area 2 = 2 * Real.pi ∧
      waveConstant 2 = 1 ∧ packingConstant 2 = 2 / Real.sqrt 3 := by
  have hv : unitBall 2 = Real.pi := by
    unfold unitBall ballVolume Space
    simp [measureReal_def, ENNReal.toReal_ofReal Real.pi_pos.le]
  norm_num [hv, waveConstant, area, packingConstant, Real.pi_pos.ne']

lemma physical_constants_three :
    unitBall 3 = Real.pi * 4 / 3 ∧ area 3 = 4 * Real.pi ∧
      waveConstant 3 = Real.pi ∧ packingConstant 3 = Real.sqrt 2 := by
  have hv : unitBall 3 = Real.pi * 4 / 3 := by
    unfold unitBall ballVolume Space
    simp [measureReal_def, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  have hs : area 3 = 4 * Real.pi := by
    unfold area
    rw [hv]
    push_cast
    ring
  refine ⟨hv,hs,?_,by norm_num [packingConstant]⟩
  rw [waveConstant, hs]
  norm_num
  field_simp
  norm_num

lemma constants_pos {m : ℕ} (hm : m = 2 ∨ m = 3) :
    0 < unitBall m ∧ 0 < waveConstant m ∧ 0 < packingConstant m := by
  rcases hm with rfl | rfl
  · obtain ⟨hv,_,ha,hβ⟩ := physical_constants_two
    rw [hv,ha,hβ]
    exact ⟨Real.pi_pos,one_pos,by positivity⟩
  · obtain ⟨hv,_,ha,hβ⟩ := physical_constants_three
    rw [hv,ha,hβ]
    exact ⟨by positivity,Real.pi_pos,by positivity⟩

abbrev directions (m : ℕ) : Measure (Direction (Space m)) :=
  angular (volume : Measure (Space m))

abbrev Fields (m : ℕ) := Lp ℂ 2 (directions m)

/-- Positive phase convention for the field. -/
def planeWave {m : ℕ} (k : ℝ) (x : Space m) (u : Direction (Space m)) : ℂ :=
  Complex.exp (((k * ⟪u.val, x⟫_ℝ : ℝ) : ℂ) * Complex.I)

lemma planeWave_mem {m : ℕ} [NeZero m] (k : ℝ) (x : Space m) :
    MemLp (planeWave k x) 2 (directions m) := by
  have h : Continuous (planeWave k x) := by unfold planeWave; fun_prop
  refine (memLp_const (1 : ℂ)).of_le h.aestronglyMeasurable ?_
  exact ae_of_all _ (fun u => by
    change ‖planeWave k x u‖ ≤ ‖(1:ℂ)‖
    rw [planeWave, Complex.norm_exp_ofReal_mul_I, norm_one])

def wave {m : ℕ} [NeZero m] (k : ℝ) (x : Space m) : Fields m :=
  (planeWave_mem k x).toLp (planeWave k x)

def cubeWeight {n : ℕ} (δ : ℝ) (d : Fields (n+1)) : Vec (n+1) → ℝ :=
  selectedWeight n (waveConstant (n+1)) δ d ∘ euclidean (n+1)

def exactCoefficient {m : ℕ} (d : Fields m) :=
  exactValue (directions m) d m (coefficient m (unitBall m) (waveConstant m) (packingConstant m))

def selectedLevel {m : ℕ} (δ : ℝ) (d : Fields m) :=
  level m (waveConstant m) (packingConstant m) δ d

def centerDensity (m : ℕ) (δ : ℝ) := density m (packingConstant m) δ

/-- With the paper's explicit physical constants, all of the polar hypotheses
of the limiting shape theorem hold in the packing coordinates. -/
theorem physical_threshold {n : ℕ} (hm : n+1 = 2 ∨ n+1 = 3)
    {δ : ℝ} (hδ : 0 < δ) {d : Fields (n+1)} (hd : d ≠ 0)
    (hos : ∀ᵐ u ∂directions (n+1), d u * d (antipode u) = 0) :
    let ν := centerDensity (n+1) δ
    let W := cubeWeight δ d
    let τ := selectedLevel δ d
    let L := exactCoefficient d
    Threshold volume W ν τ ∧ 0 < L ∧
      (∫ x, W x * filled W ν τ x) = ((n+1 : ℕ) : ℝ) * τ ∧
      pairingSq (n+1 : ℕ) d = L * (∫ x, W x * filled W ν τ x) := by
  obtain ⟨_,ha,hβ⟩ := constants_pos hm
  have hdim : Module.finrank ℝ (Space (n+1)) = n+1 := by simp [Space]
  obtain ⟨ht,hp,hL,he⟩ := one_sided_threshold hdim (by omega) ha hβ hδ hd hos
  obtain ⟨ht',hw⟩ := pull_threshold (coordinates_preserving (n+1)) ht
  dsimp only [centerDensity,cubeWeight,selectedLevel,exactCoefficient]
  simp only [Nat.cast_succ]
  exact ⟨ht',hL,hw.trans hp,he.trans (congrArg (_ * ·) hw.symm)⟩

end Beamforming.Polar
end
