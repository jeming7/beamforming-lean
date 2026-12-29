import Packing
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Data.Set.Card

/-!
# Lower count for periodic arrangements in Euclidean balls

Each member of the motif generates a different cubical tiling. The tiles
covering a ball of radius R have their lower corners in a concentric ball
of radius R + m L. Sum the resulting volume inequalities over the motif.
All corners are counted only once by the spacing hypothesis.
-/

namespace Beamforming.Packing
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

abbrev Euclid (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev Index (m : ℕ) (I : Type) := (Fin m → ℤ) × I

variable {m : ℕ} {I : Type} {δ L : ℝ}

def euclideanCopies (L : ℝ) (X : I → Vec m) (z : Index m I) : Euclid m :=
  WithLp.toLp 2 (copies L X z)

theorem euclidean_separation {X : I → Vec m} (_hδ : 0 < δ) (hs : Spaced δ (copies L X))
    (u v : Index m I) (h : dist (euclideanCopies L X u) (euclideanCopies L X v) < δ) :
    u = v := by
  by_contra hne
  have hsq := pow_lt_pow_left₀ h dist_nonneg (by decide : (2:ℕ) ≠ 0)
  rw [EuclideanSpace.dist_sq_eq] at hsq
  simp only [Real.dist_eq, sq_abs] at hsq
  exact (not_lt.mpr (hs u v hne)) hsq

/-- A separated indexed family has only finitely many indices in any ball. -/
theorem finite_inside {α : Type} {F : α → Euclid m} (hδ : 0 < δ)
    (hs : ∀ u v, dist (F u) (F v) < δ → u = v) (r : ℝ) :
    {z | F z ∈ ball (0 : Euclid m) r}.Finite := by
  let S := {z | F z ∈ ball (0 : Euclid m) r}
  obtain ⟨T,_,hT,hcover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0 : Euclid m) r).totallyBounded (δ/2) (by positivity)
  have hsel (z : S) : ∃ t : T, dist (F z.val) t.val < δ/2 := by
    obtain ⟨t,ht,hzt⟩ := mem_iUnion₂.mp (hcover (ball_subset_closedBall z.property))
    exact ⟨⟨t,ht⟩,hzt⟩
  choose pick hpick using hsel
  have hinj : Function.Injective pick := by
    intro z w he
    have hz := hpick z
    rw [he] at hz
    exact Subtype.ext (hs _ _ (lt_of_le_of_lt (dist_triangle_right _ _ (pick w).val)
      (by linarith [hpick w])))
  letI : Finite T := Set.finite_coe_iff.mpr hT
  exact Set.finite_coe_iff.mp (Finite.of_injective pick hinj)

private def tile (a : Vec m) (L : ℝ) : Set (Euclid m) :=
  WithLp.ofLp ⁻¹' Icc a (fun i => a i + L)

private theorem tile_volume (a : Vec m) (L : ℝ) :
    volume (tile a L) = ENNReal.ofReal L ^ m := by
  unfold tile
  rw [(PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

private theorem tile_cover (hL : 0 < L) (X : I → Vec m) (i : I) (y : Euclid m) :
    ∃ z : Index m I, z.2 = i ∧ y ∈ tile (copies L X z) L := by
  let z : Index m I := (fun k => ⌊(y k - X i k) / L⌋, i)
  refine ⟨z, rfl, ?_⟩
  have lo (k) : copies L X z k ≤ y k := by
    have h := (le_div_iff₀ hL).mp (Int.floor_le ((y k - X i k)/L))
    dsimp [copies, z]
    linarith
  have hi (k) : y k ≤ copies L X z k + L := by
    have h := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one ((y k - X i k)/L))
    dsimp [copies, z]
    linarith
  exact ⟨lo,hi⟩

private theorem corner_near (hL : 0 < L) {a : Vec m} {y : Euclid m} (hy : y ∈ tile a L) :
    dist (WithLp.toLp 2 a : Euclid m) y ≤ (m:ℝ)*L := by
  have hd (k) : dist ((WithLp.toLp 2 a : Euclid m) k) (y k) ^ 2 ≤ L ^ 2 := by
    change dist (a k) (y k) ^ 2 ≤ L ^ 2
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hy.1 k))]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (hy.1 k))
      (sub_le_iff_le_add'.mpr (hy.2 k)) _
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ (m:ℝ)*L)).mp
  rw [EuclideanSpace.dist_sq_eq]
  calc
    _ ≤ ∑ _k : Fin m, L^2 := Finset.sum_le_sum (fun k _ => hd k)
    _ = (m:ℝ)*L^2 := by simp
    _ ≤ ((m:ℝ)*L)^2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) m

private theorem motif_cover_bound [DecidableEq I] (hL : 0 < L) (X : I → Vec m) (i : I)
    (r : ℝ) (s : Finset (Index m I))
    (hin : ∀ z, euclideanCopies L X z ∈ ball (0 : Euclid m) (r + m*L) → z ∈ s) :
    (volume (ball (0 : Euclid m) r)).toReal ≤ ∑ _z ∈ s.filter (fun z => z.2 = i), L^m := by
  let A := s.filter (fun z => z.2 = i)
  have hcov : ball (0 : Euclid m) r ⊆ ⋃ z ∈ A, tile (copies L X z) L := by
    intro y hy
    obtain ⟨z,hi,hz⟩ := tile_cover hL X i y
    have hclose : dist (euclideanCopies L X z) y ≤ (m:ℝ)*L := corner_near hL hz
    have hinball : euclideanCopies L X z ∈ ball (0 : Euclid m) (r + m*L) := by
      apply mem_ball.mpr
      have hy' := mem_ball.mp hy
      exact (dist_triangle _ y _).trans_lt (by linarith)
    exact mem_iUnion₂.mpr ⟨z,Finset.mem_filter.mpr ⟨hin z hinball,hi⟩,hz⟩
  have hv := (measure_mono (μ := volume) hcov).trans
    (measure_biUnion_finset_le A (fun z => tile (copies L X z) L))
  simp only [tile_volume] at hv
  have hn : ∀ _z ∈ A, ENNReal.ofReal L ^ m ≠ ∞ :=
    fun _ _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hn) hv
  rw [ENNReal.toReal_sum hn] at hr
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hL.le] using hr

/-- A lower count uniform in the motif positions and radius. -/
theorem periodic_cover_bound [Fintype I] {X : I → Vec m} (hL : 0 < L) (hδ : 0 < δ)
    (hs : Spaced δ (copies L X)) (r : ℝ) :
    (Fintype.card I : ℝ) * (volume (ball (0 : Euclid m) r)).toReal ≤
    ((range (euclideanCopies L X) ∩ ball (0 : Euclid m) (r + m*L)).ncard : ℝ) * L^m := by
  classical
  let F := euclideanCopies L X
  let S := {z | F z ∈ ball (0 : Euclid m) (r + m*L)}
  have hsep : ∀ u v, dist (F u) (F v) < δ → u = v := euclidean_separation hδ hs
  have hfin : S.Finite := finite_inside hδ hsep _
  have hinj : Function.Injective F := fun u v huv =>
    hsep _ _ (by rw [huv,dist_self]; exact hδ)
  have himg : range F ∩ ball (0 : Euclid m) (r + m*L) = F '' S := by
    ext x
    constructor
    · rintro ⟨⟨z,rfl⟩,hx⟩
      exact ⟨z,hx,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,rfl⟩,hz⟩
  change _ ≤ ((range F ∩ _).ncard : ℝ) * _
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_eq_toFinset_card S hfin]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    motif_cover_bound hL X i r hfin.toFinset (fun _ hz => hfin.mem_toFinset.mpr hz))
  simp_rw [Finset.sum_filter] at h
  rw [Finset.sum_comm (s := Finset.univ) (t := hfin.toFinset)] at h
  simpa using h

end
end Beamforming.Packing
