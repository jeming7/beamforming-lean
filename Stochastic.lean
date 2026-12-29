import Bridge
import Finite

/-!
# Theorem 3 for stochastic fields

The objective below is the infimum over physical drives and feasible layouts.
The position measure ν integrates the packing gauge, μ is the law of directions,
and ρ is the law of the random errors. The hypotheses permit any measurable
unit response, in particular the plane wave of the manuscript. Independence is
required across agents for each direction separately.
-/

open MeasureTheory ProbabilityTheory Beamforming
open scoped InnerProductSpace

namespace BeamNoise

variable {P E Ω : Type*} [NormedAddCommGroup P] [MeasurableSpace P] [MeasurableAdd P]
    [MeasurableSpace E] [MeasurableSpace Ω] {n : ℕ}

/-- Mean integrated squared residual of a specified physical design. -/
noncomputable def designLoss (μ : Measure E) (ρ : Measure Ω)
    (g : P → E → ℂ) (d : E → ℂ) (ζ : (Fin n → P) → E → Fin n → Ω → ℂ)
    (X : Fin n → P) (w : Fin n → ℂ) : ℝ :=
  ∫ ω, ∫ u, ‖(∑ i, w i * ζ X u i ω * g (X i) u) - d u‖ ^ 2 ∂μ ∂ρ

/-- The optimization permits arbitrary complex drives. -/
noncomputable def minimumLoss (μ : Measure E) (ρ : Measure Ω)
    (g : P → E → ℂ) (d : E → ℂ) (ζ : (Fin n → P) → E → Fin n → Ω → ℂ)
    (D : Set P) (δ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ X, feasible D δ X ∧ ∃ w, designLoss μ ρ g d ζ X w = r}

/-- The gauge inequality applies to all finite separated sets, including singletons. -/
def packs (ν : Measure P) (δ : ℝ) (K : P → ℝ) : Prop :=
  ∀ m : ℕ, ∀ X : Fin m → P, (∀ i j, i ≠ j → δ ≤ ‖X i - X j‖) →
    ∀ᵐ y ∂ν, ∑ i, K (y - X i) ≤ 1

variable {μ : Measure E} [IsProbabilityMeasure μ] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {γ : ℂ} {m₂ δ : ℝ} {ζ : (Fin n → P) → E → Fin n → Ω → ℂ}
    (D : Set P) (ν : Measure P) [Measure.IsAddRightInvariant ν]
    (g : P → E → ℂ) (d : E → ℂ) (z : Lp ℂ 2 μ) (hz : z ≠ 0)
    (hγ : γ ≠ 0) (hvar : ‖γ‖ ^ 2 < m₂)
    (hd : MemLp d 2 μ) (hdm : Measurable d)
    (hg : ∀ x u, ‖g x u‖ = 1) (hgm : ∀ x, Measurable (g x))
    (hζm : ∀ X, feasible D δ X → ∀ i, Measurable (fun p : E × Ω => ζ X p.1 i p.2))
    (hmean : ∀ X, feasible D δ X → ∀ u i, (∫ ω, ζ X u i ω ∂ρ) = γ)
    (hm₂ : ∀ X, feasible D δ X → ∀ u i, (∫ ω, ‖ζ X u i ω‖ ^ 2 ∂ρ) = m₂)
    (hind : ∀ X, feasible D δ X → ∀ u, iIndepFun (ζ X u) ρ)
    (K : P → ℝ) (hK : Integrable K ν) (hK0 : ∀ y, 0 ≤ K y)
    (hKe : ∀ y, K (-y) = K y) (hB : 0 < ∫ y, K y ∂ν)
    (hpack : packs ν δ K)

include hz hγ hvar hdm hζm hmean hm₂ hind hK hK0 hKe hB hpack

/-- The interval for a majorant. The threshold may be any real satisfying
the majorant, hence in particular any admissible nonnegative threshold. -/
theorem stochastic_interval {t : ℝ} (Φ : P → ℝ)
    (hΦ : Integrable Φ ν) (hΦ0 : ∀ y, 0 ≤ Φ y)
    (hmajor : ∀ x ∈ D, power z ((unit_mem (μ := μ) (hgm x) (hg x)).toLp (g x)) ≤
      t + (∫ y, K (x - y) * Φ y ∂ν) / (∫ y, K y ∂ν))
    (X : Fin n → P) (hX : feasible D δ X) (w : Fin n → ℂ) :
    let χ := ‖γ‖ ^ 2 / (m₂ - ‖γ‖ ^ 2)
    let G := fun x => (unit_mem (μ := μ) (hgm x) (hg x)).toLp (g x)
    ‖⟪z,hd.toLp d⟫_ℂ‖ ^ 2 / (‖z‖^2 + χ * ((n : ℝ)*t +
      (∫ y, Φ y ∂ν) / (∫ y, K y ∂ν))) ≤ minimumLoss μ ρ g d ζ D δ ∧
    minimumLoss μ ρ g d ζ D δ ≤ designLoss μ ρ g d ζ X w ∧
    designLoss μ ρ g d ζ X w =
      ‖(∑ i, (γ * w i) • G (X i)) - hd.toLp d‖^2 + (∑ i, ‖γ * w i‖^2) / χ := by
  let G := fun x => (unit_mem (μ := μ) (hgm x) (hg x)).toLp (g x)
  have hc : 0 < ‖γ‖ ^ 2 / (m₂ - ‖γ‖ ^ 2) :=
    div_pos (pow_pos (norm_pos_iff.mpr hγ) 2) (sub_pos.mpr hvar)
  have hζ (Y : Fin n → P) (hY : feasible D δ Y) (u : E) (i : Fin n) :
      MemLp (ζ Y u i) 2 ρ := by
    have hm : Measurable (ζ Y u i) :=
      (hζm Y hY i).comp (measurable_const.prodMk measurable_id)
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    by_contra hn
    exact (lt_of_le_of_lt (sq_nonneg ‖γ‖) hvar).ne ((integral_undef hn).symm.trans (hm₂ Y hY u i))
  have ho : minimumLoss μ ρ g d ζ D δ =
      optimum (‖γ‖ ^ 2 / (m₂ - ‖γ‖ ^ 2)) (hd.toLp d) (feasible D δ)
        (fun Y : Fin n → P => G ∘ Y) :=
    expected_optimum (feasible D δ) (fun Y : Fin n → P => g ∘ Y) d hγ hvar hd hdm
      (fun Y i => hg (Y i)) (fun Y i => hgm (Y i)) hζm hζ hmean hm₂ hind
  have hw : designLoss μ ρ g d ζ X w =
      error (‖γ‖ ^ 2 / (m₂ - ‖γ‖ ^ 2)) (hd.toLp d) (G ∘ X) (fun i => γ * w i) :=
    expected_cost w (g ∘ X) d hγ hvar hd hdm (fun i => hg (X i)) (fun i => hgm (X i))
      (hζm X hX) (hζ X hX) (hmean X hX) (hm₂ X hX) (hind X hX)
  obtain ⟨hl, hu⟩ := finite_array_interval D ν G (hd.toLp d) z hz hc K Φ hK hK0 hKe hB
    (fun Y hY => hpack n Y hY.2) hΦ hΦ0 hmajor X hX (fun i => γ * w i)
  exact ⟨hl.trans_eq ho.symm, ho.trans_le (hu.trans_eq hw.symm), hw⟩

/-- Clipping replaces the global majorant condition by a local averaging
estimate and a support test. Singleton packing follows directly from packs. -/
theorem stochastic_clipped_interval {τ ε r : ℝ} (A : Set P) (U : P → ℝ)
    (hsupp : ∀ y, r < ‖y‖ → K y = 0)
    (hΦ : Integrable (Gauge.clipped A U τ) ν)
    (hA : ∀ x ∈ D, τ + ε < power z ((unit_mem (μ := μ) (hgm x) (hg x)).toLp (g x)) →
      ∀ y, ‖y - x‖ ≤ r → y ∈ A)
    (havg : ∀ x ∈ D, Integrable (fun y => K (x - y) * U y) ν)
    (happrox : ∀ x ∈ D, |power z ((unit_mem (μ := μ) (hgm x) (hg x)).toLp (g x)) -
        (∫ y, K (x - y) * U y ∂ν) / (∫ y, K y ∂ν)| ≤ ε)
    (X : Fin n → P) (hX : feasible D δ X) (w : Fin n → ℂ) :
    let χ := ‖γ‖ ^ 2 / (m₂ - ‖γ‖ ^ 2)
    let G := fun x => (unit_mem (μ := μ) (hgm x) (hg x)).toLp (g x)
    ‖⟪z,hd.toLp d⟫_ℂ‖ ^ 2 / (‖z‖^2 + χ * ((n : ℝ)*(τ+ε) +
      (∫ y, Gauge.clipped A U τ y ∂ν) / (∫ y, K y ∂ν))) ≤ minimumLoss μ ρ g d ζ D δ ∧
    minimumLoss μ ρ g d ζ D δ ≤ designLoss μ ρ g d ζ X w ∧
    designLoss μ ρ g d ζ X w =
      ‖(∑ i, (γ * w i) • G (X i)) - hd.toLp d‖^2 + (∑ i, ‖γ * w i‖^2) / χ := by
  have hK1 : ∀ᵐ y ∂ν, K y ≤ 1 := by
    simpa using hpack 1 (fun _ => 0) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  exact stochastic_interval D ν g d z hz hγ hvar hd hdm hg hgm hζm hmean hm₂ hind
    K hK hK0 hKe hB hpack _ hΦ (Gauge.clipped_nonneg A U τ)
    (Gauge.major_of_clip
      (P := fun x => power z ((unit_mem (μ := μ) (hgm x) (hg x)).toLp (g x)))
      hB rfl hK hK0 hK1 hKe hsupp hΦ hA havg happrox) X hX w

end BeamNoise
