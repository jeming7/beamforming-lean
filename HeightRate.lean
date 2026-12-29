import CircleAction
import CircleResidual
import CircleDegree
import ThinningGrid

/-!
# Theorem 2, fixed height

No packing theorem, assumed test or planar recovery sequence is used.
The probability measure is the uniform azimuth law. The target has finite
fractional difference integral with denominator the squared chord length.
-/

open MeasureTheory ProbabilityTheory Real
namespace Beamforming.Angular
open Circle Height
noncomputable section

/-- An explicit coefficient family on the full fine grid, before thinning. -/
def gridCoeffs {d : ℝ → ℂ} (q : ℝ) (hd : Measurable d) (hd2 : MemLp d 2 azimuth)
    (M : ℕ) : Grid M → ℂ :=
  if h : 0 < M then weights M q ((normalized_mem h hd hd2).toLp (normalized M d))
  else 0

/-- A separated planar design exists at every team size. -/
theorem planar_recovery {δ χ q : ℝ} (hδ : 0 < δ) (hc : 0 < χ) (hq : 0 < q)
    {d : ℝ → ℂ} (hd : Measurable d) (hd2 : MemLp d 2 azimuth)
    (hhalf : Integrable (quotient d) (azimuth.prod azimuth)) :
    ∃ U : ℝ, 0 < U ∧ ∀ n ≥ 1,
      ∃ (P : Fin n → Plane) (a : Fin n → ℂ),
        (∀ i j, i ≠ j → δ^2 ≤ sqDist P i j) ∧
        error χ (hd2.toLp d) (planarL2 azimuth q ∘ P) a ≤ U / Real.sqrt n := by
  obtain ⟨D,hD⟩ := degree_bound hq hδ
  have hr (M : ℕ) (hM : 1 ≤ M) :
      ‖(∑ i, gridCoeffs q hd hd2 M i • planarL2 azimuth q (site q i)) - hd2.toLp d‖^2 ≤
        errorConstant d / (M:ℝ) := by
    simp only [gridCoeffs, dif_pos (show 0 < M from hM)]
    rw [action_norm hq (normalized M d) d (normalized_mem hM hd hd2) hd2]
    exact residual hM hd hd2 hhalf
  refine Thinning.grid_rate (B := 4096 * ‖hd2.toLp d‖ * (Real.sqrt (errorConstant d) +
    ‖hd2.toLp d‖)) (D := D) hδ hc q (hd2.toLp d) (gridCoeffs q hd hd2) hD hr ?_
  intro M hM
  have hx := hr M hM
  simp only [gridCoeffs, dif_pos (show 0 < M from hM)] at hx ⊢
  exact weights_energy hM q _ _ (normalized_norm hM hd hd2) (errorConstant_nonneg d) hx

/-- The two-sided rate for the actual azimuthal field, with no analytic
input beyond the target class of Theorem 2. It holds for all n ≥ 1. -/
theorem fixed_height_rate {δ H χ k α : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H)
    (hc : 0 < χ) (hk : 0 < k) (hα : |α| < π / 2)
    {d : ℝ → ℂ} (hd : Measurable d) (hd2 : MemLp d 2 azimuth)
    (hne : hd2.toLp d ≠ 0) (hhalf : Integrable (quotient d) (azimuth.prod azimuth)) :
    ∃ c U : ℝ, 0 < c ∧ 0 < U ∧ ∀ n : ℕ, 1 ≤ n →
      c / Real.sqrt n ≤ optimum χ (hd2.toLp d) (inSlab (n := n) Set.univ δ H)
        (physicalL2 azimuth k α) ∧
      optimum χ (hd2.toLp d) (inSlab (n := n) Set.univ δ H)
        (physicalL2 azimuth k α) ≤ U / Real.sqrt n := by
  have hq := mul_pos hk (Real.cos_pos_of_mem_Ioo (abs_lt.mp hα))
  obtain ⟨c,hc0,hlo⟩ := physical_fixed_height_lower hδ hH hc hk hα hne
  obtain ⟨U,hU,hu⟩ := planar_recovery hδ hc hq hd hd2 hhalf
  refine ⟨c,U,hc0,hU,fun n hn => ⟨hlo n hn,?_⟩⟩
  obtain ⟨P,a,hP,hcost⟩ := hu n hn
  rw [physical_optimum]
  apply le_trans _ hcost
  unfold slabError optimum
  have H0 : inSlab Set.univ δ H (P, fun _ => 0) := by
    refine ⟨fun _ => Set.mem_univ _, ?_⟩
    exact ⟨fun _ => ⟨le_rfl,hH⟩, fun i j hij => by simpa using hP i j hij⟩
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,rfl⟩
    exact error_nonneg hc _ _ _
  · refine ⟨(P,fun _ => 0),H0,a,?_⟩
    have h0 : lifted k α (fun _ : Fin n => 0) (planarL2 azimuth (k * Real.cos α) ∘ P) =
        planarL2 azimuth (k * Real.cos α) ∘ P := by
      funext i
      simp [lifted,phase]
    exact congrArg (fun f => error χ (hd2.toLp d) f a) h0

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]

/-- Direct expected loss of the physical slab field, before rephasing.
The error law can depend on the array and the team size. -/
def rawLoss (ρ : Measure Ω) (δ H k α : ℝ) (d : ℝ → ℂ)
    (n : ℕ) (ζ : Slab n → ℝ → Fin n → Ω → ℂ) : ℝ :=
  sInf {r : ℝ | ∃ X : Slab n, inSlab Set.univ δ H X ∧ ∃ w : Fin n → ℂ,
    (∫ ω, ∫ θ, ‖(∑ i, w i * ζ X θ i ω * physical k α X i θ) - d θ‖ ^ 2
      ∂azimuth ∂ρ) = r}

/-- Theorem 2 rate for the stochastic integral itself. All constants may be
chosen before specifying the individual noise laws or the number of agents. -/
theorem expected_fixed_height_rate {δ H k α : ℝ} {γ : ℂ} {m₂ : ℝ}
    (hδ : 0 < δ) (hH : 0 ≤ H) (hk : 0 < k) (hα : |α| < π / 2)
    (hγ : γ ≠ 0) (hvar : ‖γ‖^2 < m₂)
    {d : ℝ → ℂ} (hd : Measurable d) (hd2 : MemLp d 2 azimuth)
    (hne : hd2.toLp d ≠ 0) (hhalf : Integrable (quotient d) (azimuth.prod azimuth)) :
    ∃ c U : ℝ, 0 < c ∧ 0 < U ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ ζ : Slab n → ℝ → Fin n → Ω → ℂ,
      (∀ X, inSlab Set.univ δ H X → ∀ i, Measurable (fun p : ℝ × Ω => ζ X p.1 i p.2)) →
      (∀ X, inSlab Set.univ δ H X → ∀ u i, (∫ ω, ζ X u i ω ∂ρ) = γ) →
      (∀ X, inSlab Set.univ δ H X → ∀ u i, (∫ ω, ‖ζ X u i ω‖ ^ 2 ∂ρ) = m₂) →
      (∀ X, inSlab Set.univ δ H X → ∀ u, iIndepFun (ζ X u) ρ) →
      c / Real.sqrt n ≤ rawLoss ρ δ H k α d n ζ ∧
        rawLoss ρ δ H k α d n ζ ≤ U / Real.sqrt n := by
  have hχ := div_pos (pow_pos (norm_pos_iff.mpr hγ) 2) (sub_pos.mpr hvar)
  obtain ⟨c,U,hc,hU,h⟩ := fixed_height_rate hδ hH hχ hk hα hd hd2 hne hhalf
  refine ⟨c,U,hc,hU,?_⟩
  intro n hn ζ hζm hmean hm₂ hind
  have hζ (Y : Slab n) (hY : inSlab Set.univ δ H Y) (u : ℝ) (i : Fin n) :
      MemLp (ζ Y u i) 2 ρ := by
    have hm : Measurable (ζ Y u i) :=
      (hζm Y hY i).comp (measurable_const.prodMk measurable_id)
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    by_contra he
    exact (lt_of_le_of_lt (sq_nonneg ‖γ‖) hvar).ne ((integral_undef he).symm.trans (hm₂ Y hY u i))
  unfold rawLoss
  rw [expected_slab_reduction azimuth hn hδ k α H Set.univ d hγ hvar hd2 hd hζm hζ hmean hm₂ hind,
    ← physical_slab_reduction azimuth hn hδ k α _ H Set.univ (hd2.toLp d)]
  exact h n hn

#print axioms planar_recovery
#print axioms fixed_height_rate
#print axioms expected_fixed_height_rate

end
end Beamforming.Angular
