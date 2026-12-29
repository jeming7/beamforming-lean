import Rigidity
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.FieldSimp

/-!
# From a periodic packing bound to a limiting cube bound

The only geometric input is a number-density bound for infinite periodic
point sets (the packing theorem). Spacing is Euclidean, expressed using
the sum of squared coordinate differences. The finite product metric is
the sup metric, so its balls are open cubes.
-/

open Filter Topology MeasureTheory
open Beamforming.Rigidity
namespace Beamforming.Packing
noncomputable section

abbrev Vec (m : ℕ) := Fin m → ℝ

variable {m : ℕ} {δ ν : ℝ}

def sqDist (x y : Vec m) : ℝ := ∑ j, (x j - y j)^2

def Spaced {I : Type} (δ : ℝ) (X : I → Vec m) : Prop :=
  ∀ i j, i ≠ j → δ^2 ≤ sqDist (X i) (X j)

/-- The periodic arrangement, indexed by cell and point within the cell. -/
def copies {I : Type} (L : ℝ) (X : I → Vec m) (z : (Fin m → ℤ) × I) : Vec m :=
  fun k => X z.2 k + (z.1 k : ℝ) * L

/-- External packing input, specialized to one cubical period cell.
The conditional results here do not assert the sharp packing constants. -/
def PeriodicBound (m : ℕ) (δ ν : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℝ) (X : I → Vec m),
    0 < L → Spaced δ (copies L X) → (Fintype.card I : ℝ) ≤ ν * L^m

private theorem gap_different_cells (x y L δ : ℝ) (i j : ℤ) (hne : i ≠ j)
    (hl : 0 < L) (hx : |x - y| ≤ L - δ) :
    δ ≤ |(x + (i : ℝ) * L) - (y + (j : ℝ) * L)| := by
  have hv := abs_le.mp hx
  rcases lt_or_gt_of_ne hne with ij | ji
  · have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Int.add_one_le_of_lt ij)
    have sep := mul_le_mul_of_nonneg_right h hl.le
    exact le_trans (by linarith) (neg_le_abs _)
  · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Int.add_one_le_of_lt ji)
    have sep := mul_le_mul_of_nonneg_right h hl.le
    exact le_trans (by linarith) (le_abs_self _)

/-- All translated copies are separated. For different cells take a
coordinate with unequal integer translations and use the gap in it. -/
theorem copies_spaced {I : Type} {X : I → Vec m} (hd : 0 < δ) (sep : Spaced δ X)
    {s : ℝ} (hs : 0 ≤ s) (width : ∀ i j k, |X i k - X j k| ≤ s) :
    Spaced δ (copies (s + δ) X) := by
  rintro ⟨u, i⟩ ⟨v, j⟩ ne
  by_cases same : u = v
  · subst v
    have ij : i ≠ j := fun e => ne (by rw [e])
    simpa only [sqDist, copies, add_sub_add_right_eq_sub] using sep i j ij
  · obtain ⟨k, hk⟩ : ∃ k, u k ≠ v k := not_forall.mp (fun e => same (funext e))
    have gap : δ ≤ |copies (s + δ) X (u,i) k - copies (s + δ) X (v,j) k| :=
      gap_different_cells _ _ _ _ _ _ hk (add_pos_of_nonneg_of_pos hs hd)
        (by simpa only [add_sub_cancel_right] using width i j k)
    have hsq := (sq_le_sq₀ hd.le (abs_nonneg _)).mpr gap
    rw [sq_abs] at hsq
    exact hsq.trans (Finset.single_le_sum (f := fun r =>
      (copies (s + δ) X (u,i) r - copies (s + δ) X (v,j) r)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k))

/-- Local count for any subset within coordinate width s. -/
theorem local_count (pack : PeriodicBound m δ ν) (hd : 0 < δ)
    {I : Type} {X : I → Vec m} (sep : Spaced δ X)
    (A : Finset I) {s : ℝ} (hs : 0 ≤ s)
    (width : ∀ i ∈ A, ∀ j ∈ A, ∀ k, |X i k - X j k| ≤ s) :
    (A.card : ℝ) ≤ ν * (s + δ)^m := by
  let F : A → Vec m := fun i => X i.val
  have sub : Spaced δ F := fun i j ij =>
    sep i j (fun e => ij (Subtype.ext e))
  have rep := copies_spaced hd sub hs
    (fun i j k => width i i.property j j.property k)
  simpa only [Fintype.card_coe] using pack A (s + δ) F (add_pos_of_nonneg_of_pos hs hd) rep

/-- Divide by the growth scale. Taking its m-th power gives the array size. -/
def scaled {I : Type} (r : ℝ) (X : I → Vec m) (i : I) : Vec m :=
  fun k => X i k / r

def inside {n : ℕ} (Y : Fin (n+1) → Vec m) (a : Vec m) (s : ℝ) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => dist (Y i) a < s / 2

theorem scaled_cube (pack : PeriodicBound m δ ν) (hd : 0 < δ)
    {n : ℕ} {X : Fin (n+1) → Vec m} (sep : Spaced δ X)
    {r : ℝ} (hr : 0 < r) (scale : r^m = ((n+1 : ℕ) : ℝ))
    (a : Vec m) {s : ℝ} (hs : 0 < s) :
    ((inside (scaled r X) a s).card : ℝ) / ((n+1 : ℕ) : ℝ) ≤ ν * (s + δ / r)^m := by
  let A := inside (scaled r X) a s
  have width (i : Fin (n+1)) (hi : i ∈ A) (j : Fin (n+1)) (hj : j ∈ A) (k : Fin m) :
      |X i k - X j k| ≤ s * r := by
    have hi' : dist (scaled r X i) a < s / 2 := (Finset.mem_filter.mp hi).2
    have hj' : dist (scaled r X j) a < s / 2 := (Finset.mem_filter.mp hj).2
    have d := dist_le_pi_dist (scaled r X i) (scaled r X j) k
    have t := dist_triangle_right (scaled r X i) (scaled r X j) a
    have scaled_lt : dist (scaled r X i k) (scaled r X j k) < s := by linarith
    rw [Real.dist_eq, scaled, scaled, ← sub_div, abs_div, abs_of_pos hr] at scaled_lt
    exact ((div_lt_iff₀ hr).mp scaled_lt).le
  have num := local_count pack hd sep A (mul_nonneg hs.le hr.le) width
  rw [← scale, div_le_iff₀ (pow_pos hr _), mul_assoc, ← mul_pow, add_mul,
    div_mul_cancel₀ _ hr.ne']
  exact num

theorem scales_diverge (m : ℕ) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (scale : ∀ n, (r n)^m = ((n+1 : ℕ) : ℝ)) : Tendsto r atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b^m))]
    with n hn
  change b^m ≤ (n : ℝ) at hn
  by_contra! h
  have hpow := pow_le_pow_left₀ (hr n).le h.le m
  rw [scale, Nat.cast_add, Nat.cast_one] at hpow
  linarith

/-- Arrays rescaled at their own cardinality. -/
def sequence (r : ℕ → ℝ) (X : (n : ℕ) → Fin (n+1) → Vec m) (n : ℕ) :=
  scaled (r n) (X n)

/-- Interior cutoff for an open cube of side s. -/
def tent (a : Vec m) (s : ℝ) (j : ℕ) (x : Vec m) : ℝ :=
  max 0 (min 1 ((j : ℝ) * (s / 2 - dist x a)))

theorem tent_bounds (a : Vec m) (s : ℝ) (j : ℕ) (x : Vec m) :
    0 ≤ tent a s j x ∧ tent a s j x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem tent_off (a : Vec m) (s : ℝ) (j : ℕ) (x : Vec m) (hx : ¬ dist x a < s / 2) :
    tent a s j x = 0 := by
  unfold tent
  exact max_eq_left ((min_le_right _ _).trans
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (not_lt.mp hx))))

theorem tent_continuous (a : Vec m) (s : ℝ) (j : ℕ) :
    Continuous (tent a s j) :=
  continuous_const.max (continuous_const.min (continuous_const.mul
    (continuous_const.sub (continuous_id.dist continuous_const))))

theorem tent_support (a : Vec m) (s : ℝ) (j : ℕ) :
    HasCompactSupport (tent a s j) := by
  apply HasCompactSupport.intro' (isCompact_closedBall a (s/2)) Metric.isClosed_closedBall
  exact fun x hx => tent_off a s j x (fun h => hx (Metric.mem_closedBall.mpr h.le))

theorem tent_sum (Y : (n : ℕ) → Fin (n+1) → Vec m) (n : ℕ) (a : Vec m) (s : ℝ) (j : ℕ) :
    empirical Y n (tent a s j) ≤ ((inside (Y n) a s).card : ℝ) / ((n+1 : ℕ) : ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i, if dist (Y n i) a < s / 2 then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact (tent_bounds a s j _).2
      · next h => exact (tent_off a s j _ h).le
    _ = _ := by
      rw [← Finset.sum_filter (fun i => dist (Y n i) a < s / 2) (fun _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl

/-- Dominated convergence for the interior approximations to a cube. -/
theorem tent_integral (μ : Measure (Vec m)) {f : Vec m → ℝ} (hf : Integrable f μ)
    (a : Vec m) (s : ℝ) :
    Tendsto (fun j => ∫ x, tent a s j x * f x ∂μ) atTop
      (𝓝 (∫ x in Metric.ball a (s/2), f x ∂μ)) := by
  rw [← integral_indicator measurableSet_ball]
  refine tendsto_integral_of_dominated_convergence
    (F := fun j x => tent a s j x * f x)
    (f := (Metric.ball a (s/2)).indicator f) (fun x => ‖f x‖) ?_ hf.norm ?_ ?_
  · intro j
    exact (tent_continuous a s j).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro j
    apply ae_of_all
    intro x
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (tent_bounds a s j x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (tent_bounds a s j x).2
  · apply ae_of_all
    intro x
    apply tendsto_nhds_of_eventually_eq
    by_cases h : dist x a < s / 2
    · have hp := sub_pos.mpr h
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (1 / (s / 2 - dist x a)))] with j hj
      rw [tent, min_eq_left ((div_le_iff₀ hp).mp hj), max_eq_right zero_le_one,
        one_mul, Set.indicator_of_mem (Metric.mem_ball.mpr h)]
    · exact Eventually.of_forall fun j => by
        simp only [tent_off a s j x h, zero_mul, Set.indicator_of_notMem (mt Metric.mem_ball.mp h)]

/-- Every vaguely convergent subsequence with an integrable limiting density
satisfies the limiting count bound on each fixed open cube. -/
theorem cube_cap (pack : PeriodicBound m δ ν) (hd : 0 < δ)
    {X : (n : ℕ) → Fin (n+1) → Vec m} (sep : ∀ n, Spaced δ (X n))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (scale : ∀ n, (r n)^m = ((n+1 : ℕ) : ℝ))
    {k : ℕ → ℕ} (hk : StrictMono k) {μ : Measure (Vec m)}
    {f : Vec m → ℝ} (hf : Integrable f μ)
    (v : VagueAlong μ (sequence r X) k f) (a : Vec m) {s : ℝ} (hs : 0 < s) :
    (∫ x in Metric.ball a (s/2), f x ∂μ) ≤ ν * s^m := by
  have hg := ((scales_diverge m hr scale).comp hk.tendsto_atTop).const_div_atTop δ
  have hlim : Tendsto (fun n => ν * (s + δ / r (k n))^m) atTop (𝓝 (ν * s^m)) := by
    have hsum := (tendsto_const_nhds (x := s)).add hg
    rw [add_zero] at hsum
    exact tendsto_const_nhds.mul (hsum.pow m)
  apply le_of_tendsto (tent_integral μ hf a s)
  apply Eventually.of_forall
  intro j
  have htest := v _ (tent_continuous a s j) (tent_support a s j)
  apply le_of_tendsto_of_tendsto' htest hlim
  intro n
  exact (tent_sum _ (k n) a s j).trans
    (scaled_cube pack hd (sep _) (hr _) (scale _) a hs)

/-- The cube estimate implies an almost everywhere density bound by
Lebesgue differentiation in the sup metric. -/
theorem density_of_cube {f : Vec m → ℝ} (hf : Integrable f volume)
    (cap : ∀ a : Vec m, ∀ s : ℝ, 0 < s →
      (∫ x in Metric.ball a (s/2), f x) ≤ ν * s^m) :
    ∀ᵐ x ∂volume, f x ≤ ν := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hf.locallyIntegrable 1]
    with x hx
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, x ∈ Metric.closedBall x (1 * t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Metric.mem_closedBall.mpr (by simpa only [dist_self, one_mul] using
      (show 0 < t from ht).le)
  have ha := hx (fun _ : ℝ => x) (fun t : ℝ => t) (l := 𝓝[>] 0) tendsto_id hm
  apply le_of_tendsto ha
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hv : volume (Metric.closedBall x t) ≤ volume (Metric.ball x t) := by
    rw [Real.volume_pi_closedBall x ht'.le, Real.volume_pi_ball x ht']
  have haeq : Metric.ball x t =ᵐ[volume] Metric.closedBall x t :=
    ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall hv
      measurableSet_ball.nullMeasurableSet (lt_of_le_of_lt hv measure_ball_lt_top).ne
  change (⨍ y in Metric.closedBall x t, f y) ≤ ν
  rw [setAverage_congr haeq.symm, setAverage_eq, measureReal_def, Real.volume_pi_ball x ht',
    Fintype.card_fin, ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg zero_le_two ht'.le) _),
    smul_eq_mul, inv_mul_eq_div, div_le_iff₀ (pow_pos (mul_pos zero_lt_two ht') _)]
  simpa only [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using
    cap x (2*t) (mul_pos zero_lt_two ht')

/-- Combined limiting density bound from the periodic input, actual
Euclidean spacing, vague convergence and an integrable limiting density. -/
theorem density_cap (pack : PeriodicBound m δ ν) (hd : 0 < δ)
    {X : (n : ℕ) → Fin (n+1) → Vec m} (sep : ∀ n, Spaced δ (X n))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (scale : ∀ n, (r n)^m = ((n+1 : ℕ) : ℝ))
    {k : ℕ → ℕ} (hk : StrictMono k)
    {f : Vec m → ℝ} (hf : Integrable f volume)
    (v : VagueAlong volume (sequence r X) k f) : ∀ᵐ x ∂volume, f x ≤ ν :=
  density_of_cube hf (fun a _ hs => cube_cap pack hd sep hr scale hk hf v a hs)

/-- A vaguely convergent integrable density cannot gain total mass. -/
theorem mass_budget {Y : (n : ℕ) → Fin (n+1) → Vec m} {k : ℕ → ℕ}
    {f : Vec m → ℝ} (hf : Integrable f volume) (v : VagueAlong volume Y k f) :
    (∫ x, f x) ≤ 1 := by
  by_contra! h
  have gt : 1 < ∫ x, 1 * f x := by simpa using h
  obtain ⟨n, hn⟩ := (v.lower hf (fun _ => 1) continuous_const
    (C := 1) (fun _ => ⟨zero_le_one, le_rfl⟩) 1 gt).exists
  have p : 0 < ((k n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.zero_lt_succ (k n)
  simp only [empirical, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, div_self p.ne', lt_self_iff_false] at hn

/-- Positivity is preserved under the same vague convergence. -/
theorem density_nonneg {Y : (n : ℕ) → Fin (n+1) → Vec m} {k : ℕ → ℕ}
    {f : Vec m → ℝ} (hf : Integrable f volume) (v : VagueAlong volume Y k f) :
    ∀ᵐ x ∂volume, 0 ≤ f x := by
  have neg : ∀ᵐ x ∂volume, (-f) x ≤ (0 : ℝ) := by
    apply density_of_cube hf.neg
    intro a s _
    have cube_pos : 0 ≤ ∫ x in Metric.ball a (s/2), f x := by
      apply ge_of_tendsto (tent_integral volume hf a s)
      refine Eventually.of_forall fun j => ?_
      apply ge_of_tendsto (v _ (tent_continuous a s j) (tent_support a s j))
      refine Eventually.of_forall fun n => ?_
      exact div_nonneg (Finset.sum_nonneg fun i _ => (tent_bounds a s j _).1) (Nat.cast_nonneg _)
    simp only [Pi.neg_apply, integral_neg, zero_mul, neg_nonpos]
    exact cube_pos
  simpa only [Pi.neg_apply, neg_nonpos] using neg

/-- All constraints of the density selection problem follow from the
periodic packing bound and vague convergence to an integrable density. -/
theorem admissible (pack : PeriodicBound m δ ν) (hd : 0 < δ)
    {X : (n : ℕ) → Fin (n+1) → Vec m} (sep : ∀ n, Spaced δ (X n))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (scale : ∀ n, (r n)^m = ((n+1 : ℕ) : ℝ))
    {k : ℕ → ℕ} (hk : StrictMono k)
    {f : Vec m → ℝ} (hf : Integrable f volume)
    (v : VagueAlong volume (sequence r X) k f) : Admissible volume ν f :=
  ⟨hf, (density_nonneg hf v).and (density_cap pack hd sep hr scale hk hf v), mass_budget hf v⟩

/-- Weak convergence from the periodic packing theorem, threshold data,
and subsequential vague-limit and power estimates. -/
theorem rigidity_of_limits (pack : PeriodicBound m δ ν) (hd : 0 < δ)
    {X : (n : ℕ) → Fin (n+1) → Vec m} (sep : ∀ n, Spaced δ (X n))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (scale : ∀ n, (r n)^m = ((n+1 : ℕ) : ℝ))
    {W : Vec m → ℝ} {τ : ℝ} (T : Threshold volume W ν τ)
    (limits : ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (t : ℕ → ℕ) (g : Vec m → ℝ), StrictMono t ∧
        VagueAlong volume (sequence r X) (s ∘ t) g ∧ Integrable g volume ∧
        (∫ x, W x * filled W ν τ x) ≤ ∫ x, W x * g x)
    (φ : Vec m → ℝ) (hc : Continuous φ) {C : ℝ} (h : ∀ x, |φ x| ≤ C) :
    Tendsto (fun n => empirical (sequence r X) n φ) atTop (𝓝 (∫ x, φ x * filled W ν τ x)) := by
  refine rigidity T ?_ φ hc h
  intro s hs
  obtain ⟨t, g, ht, v, hg, power⟩ := limits s hs
  exact ⟨t, g, ht, v, admissible pack hd sep hr scale (hs.comp ht) hg v, power⟩

#print axioms copies_spaced
#print axioms local_count
#print axioms scaled_cube
#print axioms cube_cap

#print axioms density_cap
#print axioms admissible
#print axioms rigidity_of_limits

end
end Beamforming.Packing
