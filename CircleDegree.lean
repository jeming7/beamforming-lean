import CircleExpansion

/-!
# Uniform degree bound for the square sampling grid

The common frequency shift cancels in pairwise differences. At any fixed
positive spacing and horizontal wavenumber, every neighbor belongs to a
box containing a bounded number of index pairs, independent of M.
-/

namespace Beamforming.Circle
noncomputable section
open Finset

variable {M n : ℕ}

/-- Squared Euclidean distance for grid indices, as in Height.sqDist. -/
def gridSqDist (q : ℝ) (i j : Grid M) : ℝ :=
  ((site q i).1 - (site q j).1)^2 + ((site q i).2 - (site q j).2)^2

private theorem coord_bound {q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) {R : ℕ}
    (hR : δ*q ≤ R) (a b : Ix M) (h : (freq a / q - freq b / q)^2 < δ^2) :
    a.val ≤ b.val + R ∧ b.val ≤ a.val + R := by
  rw [sq_lt_sq, abs_of_pos hδ, ← sub_div, abs_div, abs_of_pos hq, div_lt_iff₀ hq] at h
  obtain ⟨lo,hi⟩ := abs_lt.mp h
  unfold freq at lo hi
  constructor
  · exact_mod_cast (show (a.val : ℝ) ≤ b.val + (R : ℝ) by linarith)
  · exact_mod_cast (show (b.val : ℝ) ≤ a.val + (R : ℝ) by linarith)

theorem degree_bound {q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ M : ℕ, 0 < M → ∀ i : Grid M,
      (univ.filter (fun j => i ≠ j ∧ gridSqDist q i j < δ^2)).card ≤ D := by
  obtain ⟨R,hR⟩ := exists_nat_gt (δ*q)
  refine ⟨(2*R+1)^2, ?_⟩
  intro M _ i
  let box := (range (2*R+1)) ×ˢ (range (2*R+1))
  let code (j : Grid M) := (j.1.val + R - i.1.val, j.2.val + R - i.2.val)
  let s := univ.filter (fun j : Grid M => i ≠ j ∧ gridSqDist q i j < δ^2)
  have bd (j : Grid M) (hj : j ∈ s) :
      (i.1.val ≤ j.1.val + R ∧ j.1.val ≤ i.1.val + R) ∧
      (i.2.val ≤ j.2.val + R ∧ j.2.val ≤ i.2.val + R) := by
    have h := (mem_filter.mp hj).2.2
    change ((freq i.1 / q - freq j.1 / q)^2 + (freq i.2 / q - freq j.2 / q)^2 < δ^2) at h
    exact ⟨coord_bound hq hδ hR.le i.1 j.1
      ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt h),
      coord_bound hq hδ hR.le i.2 j.2 ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt h)⟩
  have hmaps : Set.MapsTo code s box := by
    intro j hj
    have h := bd j hj
    simp only [box,code,mem_coe,mem_product,mem_range]
    omega
  have hinj : Set.InjOn code s := by
    intro j hj l hl he
    have hj' := bd j hj
    have hl' := bd l hl
    simp only [code,Prod.mk.injEq] at he
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  apply (card_le_card_of_injOn code hmaps hinj).trans
  simp [box,pow_two]

theorem indexed_degree_bound {q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ) :
    ∃ D : ℕ, ∀ M : ℕ, 0 < M → ∀ (n : ℕ) (e : Fin n ↪ Grid M) (i : Fin n),
      (univ.filter (fun j => i ≠ j ∧ Height.sqDist (site q ∘ e) i j < δ^2)).card ≤ D := by
  obtain ⟨D,hD⟩ := degree_bound hq hδ
  refine ⟨D, ?_⟩
  intro M hM n e i
  refine le_trans ?_ (hD M hM (e i))
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro j hj
  have h := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _, e.injective.ne h.1, h.2⟩

end
end Beamforming.Circle
