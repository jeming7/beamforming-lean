import Field
import Noise

/-!
# Complex L² realization of the expected-error identity

The observation measure is arbitrary. This module relates the functions in
the stochastic field to their equivalence classes in the Hilbert space of
the finite-array bound.
-/

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace BeamNoise

variable {E : Type*} [MeasurableSpace E] {μ : Measure E} {n : ℕ}

theorem norm_sq_L2 (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ u, ‖f u‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  simp_rw [← @norm_sq_eq_re_inner ℂ]

private theorem sum_ae {g : Fin n → E → ℂ} (hg : ∀ i, MemLp (g i) 2 μ)
    (a : Fin n → ℂ) (s : Finset (Fin n)) :
    ⇑(∑ i ∈ s, a i • (hg i).toLp (g i)) =ᵐ[μ] fun u => ∑ i ∈ s, a i * g i u := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (a i • (hg i).toLp (g i))
        (∑ j ∈ t, a j • (hg j).toLp (g j)), Lp.coeFn_smul (a i) ((hg i).toLp (g i)),
        (hg i).coeFn_toLp, ih] with u hu hs hg' ht
    rw [hu, Pi.add_apply, hs, Pi.smul_apply, hg', ht, smul_eq_mul]

/-- Equality between the scalar directional integral and the norm
of the coherent residual in the Hilbert space of fields. -/
theorem field_integral {g : Fin n → E → ℂ} {d : E → ℂ}
    (hg : ∀ i, MemLp (g i) 2 μ) (hd : MemLp d 2 μ) (a : Fin n → ℂ) :
    (∫ u, ‖(∑ i, a i * g i u) - d u‖ ^ 2 ∂μ) =
    ‖Beamforming.field (fun i => (hg i).toLp (g i)) a - hd.toLp d‖ ^ 2 := by
  rw [norm_sq_L2]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (Beamforming.field (fun i => (hg i).toLp (g i)) a)
      (hd.toLp d), sum_ae hg a Finset.univ, hd.coeFn_toLp] with u hu hsum hd'
  rw [hu, Pi.sub_apply, Beamforming.field, hsum, hd']

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]

/-- Unit-modulus response functions on probability spaces are square integrable. -/
theorem unit_mem {f : E → ℂ} (hf : Measurable f) (habs : ∀ u, ‖f u‖ = 1) :
    MemLp f 2 μ := by
  refine (memLp_const (1 : ℂ)).of_le hf.aestronglyMeasurable ?_
  exact ae_of_all _ (fun u => by simp [habs u])

/-- The expected loss of one design is exactly the objective used for
the Hilbert-space dual and the finite-array theorem. -/
theorem expected_cost {ζ : E → Fin n → Ω → ℂ} {γ : ℂ} {m₂ : ℝ}
    (w : Fin n → ℂ) (g : Fin n → E → ℂ) (d : E → ℂ)
    (hγ : γ ≠ 0) (hvar : ‖γ‖ ^ 2 < m₂)
    (hd : MemLp d 2 μ) (hdm : Measurable d)
    (hg : ∀ i u, ‖g i u‖ = 1) (hgm : ∀ i, Measurable (g i))
    (hζm : ∀ i, Measurable (fun p : E × Ω => ζ p.1 i p.2))
    (hζ : ∀ u i, MemLp (ζ u i) 2 ρ)
    (hmean : ∀ u i, (∫ ω, ζ u i ω ∂ρ) = γ)
    (hm₂ : ∀ u i, (∫ ω, ‖ζ u i ω‖ ^ 2 ∂ρ) = m₂)
    (hind : ∀ u, iIndepFun (ζ u) ρ) :
    (∫ ω, ∫ u, ‖(∑ i, w i * ζ u i ω * g i u) - d u‖ ^ 2 ∂μ ∂ρ) =
      Beamforming.error (‖γ‖ ^ 2 / (m₂ - ‖γ‖ ^ 2)) (hd.toLp d)
        (fun i => (unit_mem (μ := μ) (hgm i) (hg i)).toLp (g i)) (fun i => γ * w i) := by
  rw [expected_error w g d hγ hvar hd hdm hg hgm hζm hζ hmean hm₂ hind]
  unfold Beamforming.error
  rw [field_integral (fun i => unit_mem (hgm i) (hg i)) hd (fun i => γ * w i)]

/-- Optimizing over arbitrary complex drives and optimizing over coherent
weights give the same infimum. The errors may vary with the layout.
Only their first and second moments must stay fixed across layouts. -/
theorem expected_optimum {Λ : Type*}
    {ζ : Λ → E → Fin n → Ω → ℂ} {γ : ℂ} {m₂ : ℝ}
    (ok : Λ → Prop) (g : Λ → Fin n → E → ℂ) (d : E → ℂ)
    (hγ : γ ≠ 0) (hvar : ‖γ‖ ^ 2 < m₂)
    (hd : MemLp d 2 μ) (hdm : Measurable d)
    (hg : ∀ X i u, ‖g X i u‖ = 1) (hgm : ∀ X i, Measurable (g X i))
    (hζm : ∀ X, ok X → ∀ i, Measurable (fun p : E × Ω => ζ X p.1 i p.2))
    (hζ : ∀ X, ok X → ∀ u i, MemLp (ζ X u i) 2 ρ)
    (hmean : ∀ X, ok X → ∀ u i, (∫ ω, ζ X u i ω ∂ρ) = γ)
    (hm₂ : ∀ X, ok X → ∀ u i, (∫ ω, ‖ζ X u i ω‖ ^ 2 ∂ρ) = m₂)
    (hind : ∀ X, ok X → ∀ u, iIndepFun (ζ X u) ρ) :
    sInf {r : ℝ | ∃ X, ok X ∧ ∃ w : Fin n → ℂ,
      (∫ ω, ∫ u, ‖(∑ i, w i * ζ X u i ω * g X i u) - d u‖ ^ 2 ∂μ ∂ρ) = r} =
    Beamforming.optimum (‖γ‖ ^ 2 / (m₂ - ‖γ‖ ^ 2)) (hd.toLp d) ok
      (fun X i => (unit_mem (μ := μ) (hgm X i) (hg X i)).toLp (g X i)) := by
  unfold Beamforming.optimum
  apply congrArg sInf
  ext r
  have he (X : Λ) (hX : ok X) (w : Fin n → ℂ) :=
    expected_cost w (g X) d hγ hvar hd hdm (hg X) (hgm X) (hζm X hX)
      (hζ X hX) (hmean X hX) (hm₂ X hX) (hind X hX)
  constructor
  · rintro ⟨X,hX,w,hw⟩
    exact ⟨X,hX,fun i => γ * w i, (he X hX w).symm.trans hw⟩
  · rintro ⟨X,hX,a,ha⟩
    let w := fun i => a i / γ
    have hw : (fun i => γ * w i) = a :=
      funext (fun i => mul_div_cancel₀ (a i) hγ)
    exact ⟨X,hX,w,(he X hX w).trans (by rw [hw]; exact ha)⟩

end BeamNoise
