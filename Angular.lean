import Bridge
import Rate

/-!
# Fixed elevation for physical angular fields

An observation is an azimuth angle in radians with an arbitrary Borel
probability law. In particular this includes discrete and restricted
azimuth laws. The three-dimensional response is defined before splitting
the vertical phase. The split is proved in the Hilbert space of fields.
-/

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace Beamforming.Angular
noncomputable section
open Height

variable {n : ℕ}

def projection (p : Plane) (θ : ℝ) : ℝ :=
  p.1 * Real.cos θ + p.2 * Real.sin θ

def planar (q : ℝ) (p : Plane) (θ : ℝ) : ℂ :=
  phase (q * projection p θ)

def physical (k α : ℝ) (X : Slab n) (i : Fin n) (θ : ℝ) : ℂ :=
  phase (k * (X.2 i * Real.sin α + Real.cos α * projection (X.1 i) θ))

theorem planar_meas (q : ℝ) (p : Plane) : Measurable (planar q p) := by
  apply Continuous.measurable
  unfold planar phase projection
  fun_prop

theorem physical_meas (k α : ℝ) (X : Slab n) (i : Fin n) :
    Measurable (physical k α X i) := by
  apply Continuous.measurable
  unfold physical phase projection
  fun_prop

theorem physical_unit (k α : ℝ) (X : Slab n) (i : Fin n) (θ : ℝ) :
    ‖physical k α X i θ‖ = 1 := phase_unit _

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem planar_mem (q : ℝ) (p : Plane) : MemLp (planar q p) 2 μ :=
  BeamNoise.unit_mem (planar_meas q p) (fun _ => phase_unit _)

theorem physical_mem (k α : ℝ) (X : Slab n) (i : Fin n) :
    MemLp (physical k α X i) 2 μ :=
  BeamNoise.unit_mem (physical_meas k α X i) (physical_unit k α X i)

def planarL2 (q : ℝ) (p : Plane) : Lp ℂ 2 μ :=
  (planar_mem μ q p).toLp (planar q p)

def physicalL2 (k α : ℝ) (X : Slab n) (i : Fin n) : Lp ℂ 2 μ :=
  (physical_mem μ k α X i).toLp (physical k α X i)

/-- The physical angular field factors in L², for every layout. -/
theorem factor_L2 (k α : ℝ) (X : Slab n) :
    physicalL2 μ k α X =
      lifted k α X.2 (planarL2 μ (k * Real.cos α) ∘ X.1) := by
  funext i
  apply Lp.ext
  unfold lifted
  simp only [Function.comp_apply]
  filter_upwards [(physical_mem μ k α X i).coeFn_toLp,
    Lp.coeFn_smul (phase (k * X.2 i * Real.sin α))
      (planarL2 μ (k * Real.cos α) (X.1 i)),
    (planar_mem μ (k * Real.cos α) (X.1 i)).coeFn_toLp] with θ hX hs hp
  rw [hs, Pi.smul_apply, smul_eq_mul]
  unfold physicalL2 planarL2
  rw [hX, hp]
  exact factor k α (X.2 i) (projection (X.1 i) θ)

theorem physical_layout_values (k α χ : ℝ) (X : Slab n) (d : Lp ℂ 2 μ) :
    Set.range (error χ d (physicalL2 μ k α X)) =
      Set.range (error χ d (planarL2 μ (k * Real.cos α) ∘ X.1)) := by
  rw [factor_L2]
  exact layout_values _ _ _ _ _ _

theorem physical_optimum (n : ℕ) (k α χ δ H : ℝ) (D : Set Plane) (d : Lp ℂ 2 μ) :
    optimum χ d (inSlab (n := n) D δ H) (physicalL2 μ k α) =
      slabError n k α χ δ H D d (planarL2 μ (k * Real.cos α)) := by
  unfold slabError
  exact congrArg (optimum χ d (inSlab (n := n) D δ H)) (funext (factor_L2 μ k α))

theorem physical_slab_reduction (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (k α χ H : ℝ) (D : Set Plane) (d : Lp ℂ 2 μ) :
    optimum χ d (inSlab (n := n) D δ H) (physicalL2 μ k α) =
      optimum χ d (fun P : Fin n → Plane => (∀ i, P i ∈ D) ∧ minHeight P δ ≤ H)
        (fun P => planarL2 μ (k * Real.cos α) ∘ P) := by
  rw [physical_optimum, slab_reduction hn hδ]

theorem physical_full_lift (hn : 0 < n) {δ H : ℝ} (hδ : 0 < δ)
    (hH : ((n-1 : ℕ) : ℝ) * δ ≤ H) (k α χ : ℝ) (D : Set Plane) (d : Lp ℂ 2 μ) :
    optimum χ d (inSlab (n := n) D δ H) (physicalL2 μ k α) =
      optimum χ d (fun P : Fin n → Plane => ∀ i, P i ∈ D)
        (fun P => planarL2 μ (k * Real.cos α) ∘ P) := by
  rw [physical_optimum, full_lift hn hδ hH]

/-- Under the same two analytic inputs as the general slab bound, the
two-sided estimate concerns the actual physical response. -/
theorem physical_fixed_height_bounds {δ H χ : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H) (hc : 0 < χ)
    (k α : ℝ) (d : Lp ℂ 2 μ)
    (htest : ∃ (z : Lp ℂ 2 μ) (K : ℝ), 0 < K ∧ 0 < ‖⟪z,d⟫_ℂ‖ ∧
      ∀ p, power z (planarL2 μ (k * Real.cos α) p) ≤ K / (1 + radius p))
    (hplanar : ∃ (U : ℝ) (N : ℕ), 0 < U ∧ ∀ n ≥ N,
      ∃ (P : Fin n → Plane) (a : Fin n → ℂ),
        (∀ i j, i ≠ j → δ^2 ≤ sqDist P i j) ∧
        error χ d (planarL2 μ (k * Real.cos α) ∘ P) a ≤ U / Real.sqrt n) :
    ∃ (c U : ℝ) (N : ℕ), 0 < c ∧ 0 < U ∧ ∀ n ≥ N,
      c / Real.sqrt n ≤ optimum χ d (inSlab (n := n) Set.univ δ H) (physicalL2 μ k α) ∧
      optimum χ d (inSlab (n := n) Set.univ δ H) (physicalL2 μ k α) ≤ U / Real.sqrt n := by
  simp only [physical_optimum]
  exact fixed_height_bounds hδ hH hc k α _ d htest hplanar

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]

/-- The raw stochastic objective for the three-dimensional physical field
reduces to the coherent planar objective with only the span constraint. -/
theorem expected_slab_reduction (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (k α H : ℝ) (D : Set Plane) (d : ℝ → ℂ)
    {ζ : Slab n → ℝ → Fin n → Ω → ℂ} {γ : ℂ} {m₂ : ℝ}
    (hγ : γ ≠ 0) (hvar : ‖γ‖ ^ 2 < m₂)
    (hd : MemLp d 2 μ) (hdm : Measurable d)
    (hζm : ∀ X, inSlab D δ H X → ∀ i, Measurable (fun p : ℝ × Ω => ζ X p.1 i p.2))
    (hζ : ∀ X, inSlab D δ H X → ∀ θ i, MemLp (ζ X θ i) 2 ρ)
    (hmean : ∀ X, inSlab D δ H X → ∀ θ i, (∫ ω, ζ X θ i ω ∂ρ) = γ)
    (hm₂ : ∀ X, inSlab D δ H X → ∀ θ i, (∫ ω, ‖ζ X θ i ω‖ ^ 2 ∂ρ) = m₂)
    (hind : ∀ X, inSlab D δ H X → ∀ θ, iIndepFun (ζ X θ) ρ) :
    sInf {r : ℝ | ∃ X : Slab n, inSlab D δ H X ∧ ∃ w : Fin n → ℂ,
      (∫ ω, ∫ θ, ‖(∑ i, w i * ζ X θ i ω * physical k α X i θ) - d θ‖ ^ 2 ∂μ ∂ρ) = r} =
      optimum (‖γ‖ ^ 2 / (m₂ - ‖γ‖ ^ 2)) (hd.toLp d)
        (fun P : Fin n → Plane => (∀ i, P i ∈ D) ∧ minHeight P δ ≤ H)
        (fun P => planarL2 μ (k * Real.cos α) ∘ P) := by
  refine Eq.trans (BeamNoise.expected_optimum (inSlab (n := n) D δ H)
    (physical k α) d hγ hvar hd hdm (physical_unit k α) (physical_meas k α)
    hζm hζ hmean hm₂ hind) ?_
  exact physical_slab_reduction μ hn hδ k α _ H D (hd.toLp d)

end
end Beamforming.Angular
