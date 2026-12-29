import TestPower
import TestPowerFar
import CompactDensity
import SmoothThreshold
import Bridge

/-! # Reduction to a far-field inequality for each polynomial test

The same fixed-test comparison controls the worst separated layout and
the collected power along a specified converging sequence. The single
remaining field hypothesis involves no team size or layout.
-/
open Filter MeasureTheory Topology
open Beamforming.Packing Beamforming.Rigidity Beamforming.Asymptotic
namespace Beamforming.Polar
noncomputable section

variable {n : ℕ} {δ k χ : ℝ}

/-- A one-sided uniform asymptotic in the physical position, expressed
in the product coordinates used for the packing theorem. -/
def PolynomialFar (n : ℕ) (k δ : ℝ) : Prop :=
  ∀ p : polynomials (n+1), polyField p ≠ 0 →
    FarEstimate (n+1) (testPower k δ (polyField p) (wave k ∘ euclidean (n+1))) (polyWeight δ p)

private theorem wave_sq (k : ℝ) (x : Space (n+1)) : ‖wave k x‖ ^ 2 = 1 := by
  rw [BeamNoise.norm_sq_L2]
  have he : (fun u => ‖wave k x u‖ ^ 2) =ᵐ[directions (n+1)] fun _ => (1 : ℝ) := by
    filter_upwards [(planeWave_mem k x).coeFn_toLp] with u hu
    rw [wave, hu, planeWave, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [integral_congr_ae he]
  simp

private theorem power_bound (hk : 0 < k) (hδ : 0 < δ) (z : Fields (n+1)) (x : Vec (n+1)) :
    testPower k δ z (wave k ∘ euclidean (n+1)) x ≤
      (k*δ)^(((n+1:ℕ):ℝ)-1) * ‖z‖^2 := by
  unfold testPower power
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (wave k (euclidean (n+1) x)) z) 2
  rwa [mul_pow, wave_sq, one_mul] at h

private theorem comparison_data (hk : 0 < k) (hδ : 0 < δ)
    (hfar : PolynomialFar n k δ) {p : polynomials (n+1)} (hp : polyField p ≠ 0) :
    let P := testPower k δ (polyField p) (wave k ∘ euclidean (n+1))
    let W := polyWeight δ p
    (∀ x, x ≠ 0 → ContinuousAt W x) ∧ AnnularEstimate (n+1) P W ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x, P x ≤ C / (1+‖x‖)^n := by
  have hc : ∀ x, x ≠ 0 → ContinuousAt (polyWeight δ p) x := by
    intro x hx
    exact (polyWeight_continuousOn δ p).continuousAt
      (isOpen_compl_singleton.mem_nhds hx)
  have hom := polyWeight_homogeneous δ p
  exact ⟨hc, (hfar p hp).annular hom,
    (hfar p hp).decay (power_bound hk hδ (polyField p)) hc hom⟩

theorem collected_along_far (hm : n+1 = 2 ∨ n+1 = 3)
    (hk : 0 < k) (hδ : 0 < δ) (hχ : 0 < χ)
    (pack : PeriodicBound (n+1) δ (centerDensity (n+1) δ)) (hfar : PolynomialFar n k δ)
    {X : (N : ℕ) → Fin (N+1) → Vec (n+1)} (sep : ∀ N, Spaced δ (X N))
    {R : ℕ → ℝ} (hr : ∀ N, 0 < R N) (hscale : ∀ N, (R N)^(n+1) = ((N+1 : ℕ) : ℝ))
    {s : ℕ → ℕ} (hs : StrictMono s) {f : Vec (n+1) → ℝ}
    (hv : VagueAlong volume (sequence R X) s f) (hf : Integrable f volume)
    {p : polynomials (n+1)} (hp : polyField p ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, collected X (wave k ∘ euclidean (n+1)) k δ χ (polyField p) (s N) ≤
      (∫ x, polyWeight δ p x * f x) + ε := by
  obtain ⟨hc,ha,C,hC,hdec⟩ := comparison_data hk hδ hfar hp
  exact collected_along (by omega) hk hδ hχ hC pack sep hr hscale hs hv hf hdec
    (polyWeight_nonneg hδ p) hc ha (polynomial_threshold hm hδ hp).1 ε hε

/-- The far-field inequality for fixed tests, together with the periodic
packing bound, implies the uniform array estimate used in the lower theorem. -/
theorem polynomial_power_of_far (hm : n+1 = 2 ∨ n+1 = 3)
    (hk : 0 < k) (hδ : 0 < δ) (hχ : 0 < χ)
    (pack : PeriodicBound (n+1) δ (centerDensity (n+1) δ)) (hfar : PolynomialFar n k δ) :
    PolynomialPower n k δ χ := by
  intro p hp ε hε
  obtain ⟨hc,ha,C,hC,hdec⟩ := comparison_data hk hδ hfar hp
  obtain ⟨T,he⟩ := polynomial_threshold hm hδ hp
  have hn : 1 < n+1 := by omega
  have hu := uniform_test_power hn hk hδ hχ hC pack hdec (polyWeight_nonneg hδ p) hc ha T
    (fun _ sep s hs => subsequence_density pack hδ T.cap sep (testScale_positive _)
      (testScale_power hn) s hs) ε hε
  filter_upwards [hu] with N hN
  intro Y hY
  let X : Fin N → Vec (n+1) := (euclidean (n+1)).symm ∘ Y
  have hX : euclidean (n+1) ∘ X = Y := by
    funext i
    simp [X]
  have hsp := (coordinates_spaced hδ X).mp (by rw [hX]; exact hY)
  have hz := hN X hsp
  rw [he] at hz
  simpa only [X, Function.comp_apply, MeasurableEquiv.apply_symm_apply] using hz

end
end Beamforming.Polar
