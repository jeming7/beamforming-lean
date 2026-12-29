import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Linarith

/-!
# The exact height criterion for a prescribed horizontal layout

The vertices are agents, so coincident horizontal positions still give distinct
vertices. An orientation is acyclic precisely when its transitive closure has
no loop. A path is built by successively adding single edges. We prove that
each longest path exists, that the outer minimum is attained, and that it
equals the least feasible height. All distances use the two horizontal
coordinates and one vertical coordinate in the same units.
-/

namespace Beamforming.Height

noncomputable section

variable {n : ℕ}

/-- Squared Euclidean distance of the two horizontal positions. -/
def sqDist (P : Fin n → ℝ × ℝ) (i j : Fin n) : ℝ :=
  ((P i).1 - (P j).1)^2 + ((P i).2 - (P j).2)^2

/-- The heights lie in the slab and all pairs meet the 3D spacing constraint. -/
def Realizes (P : Fin n → ℝ × ℝ) (δ H : ℝ) (h : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ h i ∧ h i ≤ H) ∧
  ∀ i j, i ≠ j → δ^2 ≤ sqDist P i j + (h i - h j)^2

/-- Precisely the distinct pairs strictly closer than the required spacing. -/
def Edge (P : Fin n → ℝ × ℝ) (δ : ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ sqDist P i j < δ^2

/-- Vertical gap on an edge. -/
def gap (P : Fin n → ℝ × ℝ) (δ : ℝ) (i j : Fin n) : ℝ :=
  Real.sqrt (δ^2 - sqDist P i j)

/-- Both directions are impossible because they would make a cycle. -/
structure Orientation (P : Fin n → ℝ × ℝ) (δ : ℝ) (R : Fin n → Fin n → Prop) : Prop where
  covers : ∀ i j, R i j ∨ R j i ↔ Edge P δ i j
  acyclic : ∀ i, ¬ Relation.TransGen R i i

/-- A directed path of the stated length ends at the given agent. -/
inductive Ends (P : Fin n → ℝ × ℝ) (δ : ℝ) (R : Fin n → Fin n → Prop) :
    Fin n → ℝ → Prop where
  | start (i : Fin n) : Ends P δ R i 0
  | append {i j : Fin n} {t : ℝ} :
      Ends P δ R i t → R i j → Ends P δ R j (t + gap P δ i j)

/-- Set of all directed path lengths, allowing any last vertex. -/
def lengths (P : Fin n → ℝ × ℝ) (δ : ℝ) (R : Fin n → Fin n → Prop) : Set ℝ :=
  {t | ∃ i, Ends P δ R i t}

def longest (P : Fin n → ℝ × ℝ) (δ : ℝ) (R : Fin n → Fin n → Prop) : ℝ :=
  sSup (lengths P δ R)

/-- The values over which the outer minimum is taken in the graph formula. -/
def maxima (P : Fin n → ℝ × ℝ) (δ : ℝ) : Set ℝ :=
  {t | ∃ R, Orientation P δ R ∧ longest P δ R = t}

def minHeight (P : Fin n → ℝ × ℝ) (δ : ℝ) : ℝ := sInf (maxima P δ)

variable {P : Fin n → ℝ × ℝ} {δ H : ℝ} {h : Fin n → ℝ} {R : Fin n → Fin n → Prop}

theorem sqDist_symm (P : Fin n → ℝ × ℝ) (i j : Fin n) : sqDist P i j = sqDist P j i := by
  unfold sqDist
  rw [sub_sq_comm (P i).1 (P j).1, sub_sq_comm (P i).2 (P j).2]

theorem sqDist_nonneg (P : Fin n → ℝ × ℝ) (i j : Fin n) : 0 ≤ sqDist P i j :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem edge_iff_dist (P : Fin n → ℝ × ℝ) (hd : 0 < δ) (i j : Fin n) :
    Edge P δ i j ↔ i ≠ j ∧ Real.sqrt (sqDist P i j) < δ := by
  rw [Real.sqrt_lt' hd]
  rfl

theorem gap_iff (P : Fin n → ℝ × ℝ) (δ : ℝ) (h : Fin n → ℝ) (i j : Fin n) :
    gap P δ i j ≤ |h i - h j| ↔ δ^2 ≤ sqDist P i j + (h i - h j)^2 := by
  rw [gap, Real.sqrt_le_iff, sq_abs, and_iff_right (abs_nonneg _)]
  constructor <;> intro ht <;> linarith

theorem Orientation.wf (O : Orientation P δ R) : WellFounded R := by
  letI : Std.Irrefl (Relation.TransGen R) := ⟨O.acyclic⟩
  letI : IsTrans (Fin n) (Relation.TransGen R) :=
    ⟨fun _ _ _ e f => Relation.TransGen.trans e f⟩
  exact (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen R)).mono
    (fun _ _ e => Relation.TransGen.single e)

/-- Dynamic programming on an arbitrary acyclic orientation. At each vertex
the options are the singleton path and a longest path to each predecessor,
extended by the incoming edge. -/
theorem Orientation.endpoint (O : Orientation P δ R) (j : Fin n) :
    ∃ t, Ends P δ R j t ∧ ∀ s, Ends P δ R j s → s ≤ t := by
  refine O.wf.induction (C := fun v => ∃ t, Ends P δ R v t ∧ ∀ s, Ends P δ R v s → s ≤ t) j ?_
  intro v ih
  let I := {i : Fin n // R i v}
  have prior : ∀ i : I, ∃ t, Ends P δ R i.val t ∧ ∀ s, Ends P δ R i.val s → s ≤ t :=
    fun i => ih i.val i.property
  let g : I → ℝ := fun i => (prior i).choose
  have hg (i : I) : Ends P δ R i.val (g i) ∧ ∀ s, Ends P δ R i.val s → s ≤ g i :=
    (prior i).choose_spec
  let score : Option I → ℝ
    | none => 0
    | some i => g i + gap P δ i.val v
  obtain ⟨best, hb⟩ := Finite.exists_max score
  refine ⟨score best, ?_, ?_⟩
  · cases best with
    | none => exact Ends.start v
    | some i => exact Ends.append (hg i).1 i.property
  · intro s hs
    cases hs with
    | start => exact hb none
    | @append i _ t prev last =>
      let a : I := ⟨i, last⟩
      exact le_trans (add_le_add_left ((hg a).2 t prev) _) (hb (some a))

theorem Orientation.longest_spec (O : Orientation P δ R) (hn : 0 < n) :
    IsGreatest (lengths P δ R) (longest P δ R) := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let h := fun i => (O.endpoint i).choose
  obtain ⟨j, hj⟩ := Finite.exists_max h
  have great : IsGreatest (lengths P δ R) (h j) := by
    refine ⟨⟨j, (O.endpoint j).choose_spec.1⟩, ?_⟩
    rintro t ⟨i, hi⟩
    exact ((O.endpoint i).choose_spec.2 t hi).trans (hj i)
  rw [longest, great.csSup_eq]
  exact great

/-- Heights of longest paths realize any budget at least the maximum path sum. -/
theorem Orientation.realizes (O : Orientation P δ R) (hn : 0 < n)
    (hb : longest P δ R ≤ H) : ∃ g, Realizes P δ H g := by
  let g := fun i => (O.endpoint i).choose
  have hg (i : Fin n) : Ends P δ R i (g i) ∧ ∀ s, Ends P δ R i s → s ≤ g i :=
    (O.endpoint i).choose_spec
  have onEdge (i j : Fin n) (e : R i j) : δ^2 ≤ sqDist P i j + (g i - g j)^2 := by
    have ext : g i + gap P δ i j ≤ g j :=
      (hg j).2 _ (Ends.append (hg i).1 e)
    apply (gap_iff _ _ _ _ _).mp
    linarith [neg_le_abs (g i - g j)]
  refine ⟨g, ?_, ?_⟩
  · intro i
    exact ⟨(hg i).2 _ (Ends.start i), ((O.longest_spec hn).2 ⟨i, (hg i).1⟩).trans hb⟩
  · intro i j ne
    rcases lt_or_ge (sqDist P i j) (δ^2) with near | far
    · rcases (O.covers i j).mpr ⟨ne, near⟩ with ij | ji
      · exact onEdge i j ij
      · rw [sqDist_symm P i j, sub_sq_comm]
        exact onEdge j i ji
    · exact far.trans (le_add_of_nonneg_right (sq_nonneg _))

/-- The orientation induced by feasible heights. -/
def up (P : Fin n → ℝ × ℝ) (δ : ℝ) (h : Fin n → ℝ) (i j : Fin n) : Prop :=
  Edge P δ i j ∧ h i < h j

theorem Realizes.orient (A : Realizes P δ H h) : Orientation P δ (up P δ h) := by
  constructor
  · intro i j
    constructor
    · rintro (⟨e, _⟩ | ⟨e, _⟩)
      · exact e
      · exact ⟨e.1.symm, (sqDist_symm P i j).trans_lt e.2⟩
    · intro e
      rcases lt_trichotomy (h i) (h j) with lo | eq | hi
      · exact Or.inl ⟨e, lo⟩
      · have bad := A.2 i j e.1
        rw [eq, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at bad
        exact False.elim (not_lt_of_ge bad e.2)
      · exact Or.inr ⟨⟨e.1.symm, (sqDist_symm P j i).trans_lt e.2⟩, hi⟩
  · have rises : ∀ {i j}, Relation.TransGen (up P δ h) i j → h i < h j := by
      intro i j path
      induction path with
      | single e => exact e.2
      | tail _ e ih => exact ih.trans e.2
    exact fun i path => (lt_irrefl (h i)) (rises path)

theorem Realizes.path_le (A : Realizes P δ H h) {i : Fin n} {t : ℝ}
    (p : Ends P δ (up P δ h) i t) : t ≤ h i := by
  induction p with
  | start i => exact (A.1 i).1
  | @append i j _ _ e ih =>
    have bound := (gap_iff P δ h i j).mpr (A.2 i j e.1.1)
    rw [abs_of_neg (sub_neg.mpr e.2)] at bound
    linarith

theorem Realizes.longest_le (A : Realizes P δ H h) (hn : 0 < n) :
    longest P δ (up P δ h) ≤ H := by
  obtain ⟨i, p⟩ := (A.orient.longest_spec hn).1
  exact (A.path_le p).trans (A.1 i).2

/-- An explicit lift in index order, including when all positions coincide. -/
theorem evenly_spaced (P : Fin n → ℝ × ℝ) {δ : ℝ} (hd : 0 < δ) :
    Realizes P δ (((n - 1 : ℕ) : ℝ) * δ) (fun i => (i.val : ℝ) * δ) := by
  have sep (i j : Fin n) (ij : i < j) :
      δ^2 ≤ sqDist P i j + ((i.val : ℝ) * δ - (j.val : ℝ) * δ)^2 := by
    have hij : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from ij)
    have hdiff : δ ≤ (j.val : ℝ) * δ - (i.val : ℝ) * δ := by
      linarith [mul_le_mul_of_nonneg_right hij hd.le]
    rw [sub_sq_comm ((i.val : ℝ) * δ)]
    exact le_trans ((sq_le_sq₀ hd.le (hd.le.trans hdiff)).mpr hdiff)
      (le_add_of_nonneg_left (sqDist_nonneg P i j))
  constructor
  · intro i
    have hi : i.val ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hd.le,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hd.le⟩
  · intro i j ne
    rcases lt_or_gt_of_ne ne with ij | ji
    · exact sep i j ij
    · rw [sub_sq_comm, sqDist_symm P i j]
      exact sep j i ji

/-- Acyclic orientations form a nonempty finite set. Thus the outer
infimum of the graph formula is attained. -/
theorem minHeight_spec (P : Fin n → ℝ × ℝ) {δ : ℝ} (hd : 0 < δ) :
    IsLeast (maxima P δ) (minHeight P δ) := by
  let Ω := {R : Fin n → Fin n → Prop // Orientation P δ R}
  letI : Nonempty Ω := ⟨⟨_, (evenly_spaced P hd).orient⟩⟩
  let score : Ω → ℝ := fun r => longest P δ r.val
  obtain ⟨r, hr⟩ := Finite.exists_min score
  have least : IsLeast (maxima P δ) (score r) := by
    refine ⟨⟨r.val, r.property, rfl⟩, ?_⟩
    rintro t ⟨s, hs, rfl⟩
    exact hr ⟨s, hs⟩
  rw [minHeight, least.csInf_eq]
  exact least

/-- The graph threshold is necessary and sufficient for a feasible slab. -/
theorem feasible_iff (P : Fin n → ℝ × ℝ) {δ H : ℝ} (hn : 0 < n) (hd : 0 < δ) :
    (∃ h, Realizes P δ H h) ↔ minHeight P δ ≤ H := by
  constructor
  · rintro ⟨h, A⟩
    exact ((minHeight_spec P hd).2 ⟨up P δ h, A.orient, rfl⟩).trans (A.longest_le hn)
  · intro budget
    obtain ⟨R, O, eq⟩ := (minHeight_spec P hd).1
    exact O.realizes hn (eq.trans_le budget)

theorem universal_bound (P : Fin n → ℝ × ℝ) {δ : ℝ} (hn : 0 < n) (hd : 0 < δ) :
    minHeight P δ ≤ ((n - 1 : ℕ) : ℝ) * δ :=
  (feasible_iff P hn hd).mp ⟨_, evenly_spaced P hd⟩

/-- The graph equality, with both extrema realized. For every orientation
the maximum is an actual path sum, and the minimum over orientations is
the least feasible vertical span. -/
theorem graph_minmax (P : Fin n → ℝ × ℝ) {δ : ℝ} (hn : 0 < n) (hd : 0 < δ) :
    (∀ R, Orientation P δ R → IsGreatest (lengths P δ R) (longest P δ R)) ∧
    IsLeast (maxima P δ) (minHeight P δ) ∧
    IsLeast {H : ℝ | ∃ h, Realizes P δ H h} (minHeight P δ) ∧
    minHeight P δ ≤ ((n - 1 : ℕ) : ℝ) * δ :=
  ⟨fun _ O => O.longest_spec hn, minHeight_spec P hd,
    ⟨(feasible_iff P hn hd).mpr le_rfl, fun _ => (feasible_iff P hn hd).mp⟩,
    universal_bound P hn hd⟩

/-- Coincident horizontal positions show the universal bound is sharp.
If a smaller height sufficed, flooring each normalized height would give an
injection of all n agents into n-1 slots. -/
theorem coincident (p : ℝ × ℝ) {δ : ℝ} (hn : 0 < n) (hd : 0 < δ) :
    minHeight (fun _ : Fin n => p) δ = ((n - 1 : ℕ) : ℝ) * δ := by
  let Q : Fin n → ℝ × ℝ := fun _ => p
  apply le_antisymm (universal_bound Q hn hd)
  by_contra! small
  obtain ⟨g, A⟩ := (feasible_iff Q hn hd (H := minHeight Q δ)).mpr le_rfl
  have nn (i : Fin n) : 0 ≤ g i / δ := div_nonneg (A.1 i).1 hd.le
  have slots (i : Fin n) : ⌊g i / δ⌋₊ < n - 1 :=
    (Nat.floor_lt (nn i)).mpr ((div_lt_iff₀ hd).mpr (lt_of_le_of_lt (A.1 i).2 small))
  let slot : Fin n → Fin (n-1) := fun i => ⟨_, slots i⟩
  have same (i j : Fin n) (eq : slot i = slot j) : g i - g j < δ := by
    have eq' : ⌊g i / δ⌋₊ = ⌊g j / δ⌋₊ := congrArg Fin.val eq
    have hlt := Nat.lt_floor_add_one (g i / δ)
    rw [eq'] at hlt
    have hdiff : (g i - g j) / δ < 1 := by
      rw [sub_div]
      linarith [Nat.floor_le (nn j)]
    simpa only [one_mul] using (div_lt_iff₀ hd).mp hdiff
  have hinj : Function.Injective slot := by
    intro i j eq
    by_contra ne
    have close := abs_sub_lt_iff.mpr ⟨same i j eq, same j i eq.symm⟩
    have far := (gap_iff Q δ g i j).mpr (A.2 i j ne)
    have gap_eq : gap Q δ i j = δ := by
      simp [gap, sqDist, Q, Real.sqrt_sq hd.le]
    rw [gap_eq] at far
    exact (not_lt_of_ge far) close
  have bound := Fintype.card_le_of_injective slot hinj
  simp only [Fintype.card_fin] at bound
  exact (Nat.not_le_of_lt (Nat.sub_lt hn Nat.zero_lt_one)) bound

#print axioms graph_minmax
#print axioms feasible_iff
#print axioms coincident

end
end Beamforming.Height
