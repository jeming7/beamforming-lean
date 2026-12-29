import PlanarCapGeometry

/-!
# A finite sharp count in a disk

Each center owns its open nearest-center region truncated at δ / √3.
The cuts are charged to disjoint sectors of the same disk. The resulting
area lower bound is √3 δ² / 2 without any assumption on the boundary
or the arrangement of the centers.
-/
open Real Set MeasureTheory
open scoped ENNReal Function
namespace Beamforming.PlanarCap
noncomputable section

variable {I : Type*} [Fintype I] {r δ R : ℝ}

theorem disk_area (x : ℂ) (hr : 0 < r) :
    volume.real (Metric.ball x r) = π * r^2 := by
  rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]

variable [DecidableEq I] (X : I → ℂ)

def removed (r : ℝ) (i : I) : Set ℂ :=
  ⋃ j ∈ Finset.univ.erase i, cut r (X i) (X j)

def retained (r : ℝ) (i : I) : Set ℂ := Metric.ball (X i) r \ removed X r i

theorem retained_meas (r : ℝ) (i : I) : MeasurableSet (retained X r i) :=
  measurableSet_ball.diff (MeasurableSet.biUnion (Finset.univ.erase i).countable_toSet
    (fun _ _ => cut_meas _ _ _))

theorem retained_disjoint (hr : 0 < r)
    (hspace : ∀ i j, i ≠ j → √3*r ≤ ‖X j - X i‖) :
    Pairwise (Disjoint on retained X r) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  rcases le_total ‖z-X j‖ ‖z-X i‖ with he | he
  · exact hi.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩,
      mem_cut hr (hspace i j hij) hi.1 he⟩)
  · exact hj.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩,
      mem_cut hr (hspace j i hij.symm) hj.1 he⟩)

theorem fan_sum (hr : 0 < r)
    (hspace : ∀ i j, i ≠ j → √3*r ≤ ‖X j - X i‖) (i : I) :
    (∑ j ∈ Finset.univ.erase i, volume.real (fan r (X i) (X j))) ≤
      volume.real (Metric.ball (X i) r) := by
  let S := Finset.univ.erase i
  let F := fun j => fan r (X i) (X j)
  have hd : Set.PairwiseDisjoint (↑S) F := by
    intro j hj k hk hjk
    exact fan_disjoint hr (hspace i j (Finset.mem_erase.mp hj).1.symm)
      (hspace i k (Finset.mem_erase.mp hk).1.symm) (hspace j k hjk)
  have hsub : (⋃ j ∈ S, F j) ⊆ Metric.ball (X i) r :=
    iUnion₂_subset (fun j _ => fan_ball r (X i) (X j))
  rw [← measureReal_biUnion_finset hd (fun _ _ => fan_meas _ _ _)
    (fun j _ => measure_ne_top_of_subset (fan_ball r (X i) (X j)) measure_ball_lt_top.ne)]
  exact measureReal_mono hsub measure_ball_lt_top.ne

theorem retained_area (hr : 0 < r)
    (hspace : ∀ i j, i ≠ j → √3*r ≤ ‖X j - X i‖) (i : I) :
    fraction * (π * r^2) ≤ volume.real (retained X r i) := by
  have hs : removed X r i ⊆ Metric.ball (X i) r :=
    iUnion₂_subset (fun j _ => cut_ball r (X i) (X j))
  have hrem : volume.real (removed X r i) ≤ (1 - fraction) * volume.real (Metric.ball (X i) r) := by
    refine le_trans (measureReal_biUnion_finset_le (Finset.univ.erase i)
      (fun j => cut r (X i) (X j))) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (fan_sum X hr hspace i)
      (sub_nonneg.mpr fraction_le_one))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj =>
      cut_relative hr (hspace i j (Finset.mem_erase.mp hj).1.symm))
  have he : retained X r i ∪ removed X r i = Metric.ball (X i) r := diff_union_of_subset hs
  have hu := measureReal_union_le (μ := volume) (retained X r i) (removed X r i)
  rw [he] at hu
  rw [← disk_area (X i) hr]
  linarith only [hu,hrem]

/-- Count on the physical plane at arbitrary positive spacing. -/
theorem count {I : Type*} [Fintype I] {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (X : I → ℂ) (hspace : ∀ i j, i ≠ j → δ ≤ ‖X j - X i‖) (hin : ∀ i, ‖X i‖ < R) :
    (Fintype.card I : ℝ) * (√3 / 2 * δ^2) ≤ π * (R + δ / √3)^2 := by
  classical
  let r := δ / √3
  have hr : 0 < r := by unfold r; positivity
  have hs : ∀ i j, i ≠ j → √3*r ≤ ‖X j - X i‖ := by
    intro i j hij
    rw [show √3*r = δ by unfold r; field_simp]
    exact hspace i j hij
  have hc : fraction * (π * r^2) = √3 / 2 * δ^2 := by
    unfold fraction r
    rw [div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    field_simp
  have hsub : (⋃ i, retained X r i) ⊆ Metric.ball 0 (R + r) := by
    refine iUnion_subset (fun i z hz => ?_)
    have hzi : ‖z-X i‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1
    rw [Metric.mem_ball, dist_zero_right]
    have h := norm_add_le (z-X i) (X i)
    rw [sub_add_cancel] at h
    linarith only [h,hzi,hin i]
  calc
    _ = ∑ _i : I, fraction * (π * r^2) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
    _ ≤ ∑ i, volume.real (retained X r i) :=
      Finset.sum_le_sum (fun i _ => retained_area X hr hs i)
    _ = volume.real (⋃ i, retained X r i) :=
      (measureReal_iUnion_fintype (retained_disjoint X hr hs) (retained_meas X r)
        (fun _ => measure_ne_top_of_subset (fun _ hz => hz.1) measure_ball_lt_top.ne)).symm
    _ ≤ volume.real (Metric.ball 0 (R + r)) :=
      measureReal_mono hsub measure_ball_lt_top.ne
    _ = _ := disk_area _ (add_pos_of_nonneg_of_pos hR hr)

end
end Beamforming.PlanarCap
