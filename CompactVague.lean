import Packing
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-! Vague compactness with possible mass loss at infinity. -/
open MeasureTheory Topology TopologicalSpace Filter
open Beamforming.Rigidity
open scoped OnePoint ENNReal
namespace Beamforming.Packing
noncomputable section
variable {m : ℕ}

private theorem countable_compactification (m : ℕ) :
    SecondCountableTopology (OnePoint (Vec m)) := by
  let e : Vec m → OnePoint (Vec m) := OnePoint.some
  let B := (fun S => e '' S) '' countableBasis (Vec m)
  let V := fun n : ℕ => (e '' Metric.closedBall 0 (n : ℝ))ᶜ
  have hB : IsTopologicalBasis (B ∪ Set.range V) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ (⟨S,hS,rfl⟩ | ⟨n,rfl⟩)
      · exact OnePoint.isOpenMap_coe S ((isBasis_countableBasis _).isOpen hS)
      · exact OnePoint.isOpen_compl_image_coe.mpr ⟨Metric.isClosed_closedBall,
          isCompact_closedBall _ _⟩
    intro x U hx hu
    by_cases h : x ∈ Set.range e
    · obtain ⟨y,rfl⟩ := h
      obtain ⟨S,hS,hy,hsub⟩ := (isBasis_countableBasis (Vec m)).exists_subset_of_mem_open
        (show y ∈ e ⁻¹' U from hx) (hu.preimage OnePoint.continuous_coe)
      exact ⟨e '' S, Or.inl ⟨S,hS,rfl⟩, ⟨y,hy,rfl⟩, Set.image_subset_iff.mpr hsub⟩
    · have he := OnePoint.notMem_range_coe_iff.mp h
      subst x
      obtain ⟨r,hr⟩ := ((OnePoint.isOpen_iff_of_mem hx).mp hu).2.isBounded.subset_closedBall 0
      obtain ⟨n,hn⟩ := exists_nat_gt r
      refine ⟨V n, Or.inr ⟨n,rfl⟩, OnePoint.infty_notMem_image_coe, ?_⟩
      intro z hz
      by_contra hzU
      have hz' : z ∈ Set.range e := by
        by_contra hnz
        exact hzU ((OnePoint.notMem_range_coe_iff.mp hnz).symm ▸ hx)
      obtain ⟨w,rfl⟩ := hz'
      exact hz ⟨w,Metric.closedBall_subset_closedBall hn.le (hr hzU),rfl⟩
  exact hB.secondCountableTopology (((countable_countableBasis _).image _).union
    (Set.countable_range _))

local instance : MeasurableSpace (OnePoint (Vec m)) := borel _
local instance : BorelSpace (OnePoint (Vec m)) := ⟨rfl⟩

private def empiricalProb {n : ℕ} (Y : Fin (n+1) → Vec m) :
    ProbabilityMeasure (OnePoint (Vec m)) :=
  ⟨(((n+1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ i, Measure.dirac (OnePoint.some (Y i)), by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)⟩

private theorem empiricalProb_integral {n : ℕ} (Y : Fin (n+1) → Vec m)
    (g : BoundedContinuousFunction (OnePoint (Vec m)) ℝ) :
    (∫ z, g z ∂(empiricalProb Y : Measure _)) =
      (∑ i, g (OnePoint.some (Y i))) / ((n+1 : ℕ) : ℝ) := by
  simp only [empiricalProb, ProbabilityMeasure.coe_mk, integral_smul_measure]
  rw [integral_finset_sum_measure (f := ⇑g) (μ := fun i => Measure.dirac (OnePoint.some (Y i)))
    (fun i _ => integrable_dirac (by finiteness))]
  simp [div_eq_mul_inv, mul_comm, ENNReal.toReal_add (by finiteness : (n : ℝ≥0∞) ≠ ⊤)
    (by finiteness : (1 : ℝ≥0∞) ≠ ⊤)]

/-- Every subsequence of the empirical laws has a further vague limit.
Its total mass need not be one. -/
theorem subsequence_vague (Y : (n : ℕ) → Fin (n+1) → Vec m) (s : ℕ → ℕ) :
    ∃ (t : ℕ → ℕ) (η : Measure (Vec m)), StrictMono t ∧ IsFiniteMeasure η ∧
      VagueAlong η Y (s ∘ t) (fun _ => 1) := by
  letI := countable_compactification m
  let e : Vec m → OnePoint (Vec m) := OnePoint.some
  have he : MeasurableEmbedding e := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  obtain ⟨P,_,t,ht,hP⟩ := isCompact_univ.tendsto_subseq
    (x := fun i => empiricalProb (Y (s i))) (fun _ => Set.mem_univ _)
  let η := (P : Measure _).comap e
  refine ⟨t,η,ht,inferInstance,?_⟩
  intro φ hφ hc
  have h0 : Tendsto φ (coclosedCompact (Vec m)) (𝓝 0) := by
    exact tendsto_const_nhds.congr' (hasCompactSupport_iff_eventuallyEq.mp hc).symm
  let g := BoundedContinuousFunction.mkOfCompact (OnePoint.continuousMapMk ⟨φ,hφ⟩ 0 h0)
  have hI : (∫ z, g z ∂(P : Measure _)) = ∫ x, φ x * 1 ∂η := by
    have hz : ∀ z, z ∉ Set.range e → g z = 0 := by
      intro z hz
      rw [OnePoint.notMem_range_coe_iff.mp hz]
      rfl
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← he.map_comap,
        he.integral_map]
    simp only [mul_one]
    rfl
  have hg := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP g
  simp only [Function.comp_apply, empiricalProb_integral, hI] at hg
  exact hg

#print axioms subsequence_vague
end
end Beamforming.Packing
