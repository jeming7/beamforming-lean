import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic growth of agent counts in a bounded-height slab

This proof of the packing estimate used for the rate in Theorem 2 partitions
a box into cells of side δ/2. Points in the same cell would have squared
distance less than 3δ²/4. The horizontal set is a square, which contains
the disc of the same radius. Only a uniform quadratic bound is needed.
-/

namespace SlabPacking

private noncomputable def count (s r : ℝ) : ℕ := ⌊2 * r / s⌋₊ + 1

/-- Column index of a point in [-r,r]. The extra cell includes the right endpoint. -/
private noncomputable def cell {s r : ℝ} (hs : 0 < s) (x : ℝ) (hx : |x| ≤ r) :
    Fin (count s r) :=
  ⟨⌊(x + r) / s⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
    (by linarith [(abs_le.mp hx).2]) hs.le))⟩

private theorem close_sq {s r x y : ℝ} (hs : 0 < s) (hx : |x| ≤ r) (hy : |y| ≤ r)
    (heq : cell hs x hx = cell hs y hy) :
    (x - y)^2 < s^2 := by
  have ht : ⌊(x + r) / s⌋₊ = ⌊(y + r) / s⌋₊ := congrArg Fin.val heq
  have xl := (le_div_iff₀ hs).mp (Nat.floor_le
    (div_nonneg (show 0 ≤ x + r by linarith [(abs_le.mp hx).1]) hs.le))
  have yl := (le_div_iff₀ hs).mp (Nat.floor_le
    (div_nonneg (show 0 ≤ y + r by linarith [(abs_le.mp hy).1]) hs.le))
  have xu := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one ((x + r) / s))
  have yu := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one ((y + r) / s))
  rw [ht] at xl xu
  exact sq_lt_sq' (by linarith only [xl, yu]) (by linarith only [yl, xu])

private theorem count_le {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) :
    (count s r : ℝ) ≤ (2 / s + 1) * (1 + r) := by
  unfold count
  rw [Nat.cast_add, Nat.cast_one]
  have hf := Nat.floor_le (div_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hr) hs.le)
  calc
    _ ≤ 2 * r / s + 1 := add_le_add_left hf 1
    _ = 2 / s * r + 1 := by ring
    _ ≤ _ := by linarith only [hr, div_nonneg (show (0:ℝ) ≤ 2 by norm_num) hs.le]

/-- A bound uniform in the slab thickness, linear in 1+H. -/
theorem count_explicit {δ H : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H)
    {n : ℕ} (P : Fin n → ℝ × ℝ) (h : Fin n → ℝ)
    (hsep : ∀ i j, i ≠ j → δ^2 ≤ ((P i).1 - (P j).1)^2 + ((P i).2 - (P j).2)^2 +
      (h i - h j)^2)
    (hheight : ∀ i, 0 ≤ h i ∧ h i ≤ H) (r : ℝ) (hr : 0 ≤ r) :
    ((Finset.univ.filter (fun i => max |(P i).1| |(P i).2| ≤ r)).card : ℝ) ≤
      ((2 / (δ / 2) + 1)^3 * (1 + H)) * (1 + r)^2 := by
  let s := δ / 2
  have hs : 0 < s := half_pos hδ
  have hp : 0 < (count s H : ℝ) := by
    exact_mod_cast (show 0 < count s H from Nat.succ_pos _)
  let S := Finset.univ.filter (fun i => max |(P i).1| |(P i).2| ≤ r)
  have hpos (i : S) : |(P i).1| ≤ r ∧ |(P i).2| ≤ r :=
    max_le_iff.mp (Finset.mem_filter.mp i.property).2
  have hz (i : S) : |h i| ≤ H := by
    rw [abs_of_nonneg (hheight i).1]
    exact (hheight i).2
  let assign : S → Fin (count s r) × Fin (count s r) × Fin (count s H) :=
    fun i => (cell hs _ (hpos i).1, cell hs _ (hpos i).2, cell hs _ (hz i))
  have hinj : Function.Injective assign := by
    intro i j heq
    by_contra hne
    have hdist := hsep i j (fun e => hne (Subtype.ext e))
    have cx := close_sq hs (hpos i).1 (hpos j).1 (congrArg Prod.fst heq)
    have cy := close_sq hs (hpos i).2 (hpos j).2 (congrArg (fun q => q.2.1) heq)
    have cz := close_sq hs (hz i) (hz j) (congrArg (fun q => q.2.2) heq)
    dsimp only [s] at cx cy cz
    linarith only [hdist, cx, cy, cz, sq_nonneg δ]
  have hcard := Fintype.card_le_of_injective assign hinj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hcard
  have hc' : (S.card : ℝ) ≤ (count s r : ℝ) * ((count s r : ℝ) * (count s H : ℝ)) := by
    exact_mod_cast hcard
  refine hc'.trans ?_
  rw [← mul_assoc, ← sq]
  have hr' := pow_le_pow_left₀ (Nat.cast_nonneg _) (count_le hs hr) 2
  refine (mul_le_mul_of_nonneg_right hr' hp.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (count_le hs hH) (sq_nonneg _)).trans ?_
  exact le_of_eq (by dsimp only [s]; ring)

/-- For a fixed spacing and a finite height, one constant works for every
team size, layout, and horizontal radius. -/
theorem count_bound {δ H : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (P : Fin n → ℝ × ℝ) (h : Fin n → ℝ),
      (∀ i j, i ≠ j → δ^2 ≤ ((P i).1 - (P j).1)^2 + ((P i).2 - (P j).2)^2 +
        (h i - h j)^2) →
      (∀ i, 0 ≤ h i ∧ h i ≤ H) →
      ∀ r : ℝ, 0 ≤ r →
      ((Finset.univ.filter (fun i => max |(P i).1| |(P i).2| ≤ r)).card : ℝ) ≤
        C * (1 + r)^2 := by
  have hs : 0 < δ / 2 := half_pos hδ
  have hc : 0 < 2 / (δ / 2) + 1 :=
    add_pos (div_pos (by norm_num) hs) one_pos
  refine ⟨(2 / (δ / 2) + 1)^3 * (1 + H), mul_pos (pow_pos hc 3)
    (add_pos_of_pos_of_nonneg one_pos hH), ?_⟩
  exact fun P h hsep hheight r hr => count_explicit hδ hH P h hsep hheight r hr

end SlabPacking
