import Thinning
import Height
import Mathlib.Data.Fin.Embedding

/-!
# Finite planar layouts with exactly the required number of agents

Replace unused sites by points of a ray beyond the first-coordinate
extent of the original layout. Additional zero drives use the same ray.
This keeps the realized field and the sum of squared coefficients unchanged.
-/

open Finset
namespace Beamforming.Thinning
open Height

variable {m n D : ℕ} {δ χ : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem gap_sq (hδ : 0 < δ) (Q : Fin n → ℝ × ℝ) (i j : Fin n)
    (h : δ ≤ (Q i).1 - (Q j).1) : δ ^ 2 ≤ sqDist Q i j := by
  unfold sqDist
  exact (pow_le_pow_left₀ hδ.le h 2).trans (le_add_of_nonneg_right (sq_nonneg _))

/-- Completion on the unrestricted plane, including when no drive is active. -/
theorem pad (hm : m ≤ n) (hδ : 0 < δ) (χ : ℝ) (d : V) (g : ℝ × ℝ → V)
    (P : Fin m → ℝ × ℝ) (a : Fin m → ℂ)
    (hsep : ∀ i j, i ≠ j → a i ≠ 0 → a j ≠ 0 → δ^2 ≤ sqDist P i j) :
    ∃ (Q : Fin n → ℝ × ℝ) (b : Fin n → ℂ),
      (∀ i j, i ≠ j → δ^2 ≤ sqDist Q i j) ∧
      error χ d (g ∘ Q) b = error χ d (g ∘ P) a := by
  let e := Fin.castLEEmb hm
  let b := Function.extend e a (fun _ => 0)
  let P' := Function.extend e P (fun _ => 0)
  have hb (i) : b (e i) = a i := e.injective.extend_apply _ _ _
  have hb0 (i) (hi : i ∉ Set.range e) : b i = 0 := Function.extend_apply' _ _ _ hi
  have hp (i) : P' (e i) = P i := e.injective.extend_apply _ _ _
  let R := ∑ i, |(P i).1|
  have hR (j : Fin m) : (P j).1 ≤ R :=
    (le_abs_self _).trans (single_le_sum (f := fun i => |(P i).1|)
      (fun _ _ => abs_nonneg _) (mem_univ j))
  let ray (i : Fin n) : ℝ × ℝ := (R + ((i.val : ℝ) + 1) * δ, 0)
  let Q := fun i : Fin n => if b i = 0 then ray i else P' i
  have hq0 (i) (hi : b i = 0) : Q i = ray i := if_pos hi
  have hq (i) (hi : b i ≠ 0) : ∃ j, e j = i ∧ Q i = P j := by
    obtain ⟨j,hj⟩ : i ∈ Set.range e := Classical.byContradiction (fun hh => hi (hb0 i hh))
    refine ⟨j, hj, ?_⟩
    rw [show Q i = P' i from if_neg hi, ← hj, hp]
  have hfar (i j) (hi : b i = 0) (hj : b j ≠ 0) : δ^2 ≤ sqDist Q i j := by
    obtain ⟨k, _, hk⟩ := hq j hj
    apply gap_sq hδ
    rw [hq0 i hi, hk]
    dsimp [ray]
    nlinarith only [hR k, mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hδ.le]
  have hray (i j : Fin n) (hi : b i = 0) (hj : b j = 0) (hji : j < i) :
      δ^2 ≤ sqDist Q i j := by
    apply gap_sq hδ
    rw [hq0 i hi, hq0 j hj]
    dsimp [ray]
    have hgap : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from hji)
    nlinarith only [mul_le_mul_of_nonneg_right hgap hδ.le]
  refine ⟨Q,b,?_,?_⟩
  · intro i j hij
    by_cases hi : b i = 0
    · by_cases hj : b j = 0
      · rcases lt_or_gt_of_ne hij with h | h
        · rw [sqDist_symm]
          exact hray j i hj hi h
        · exact hray i j hi hj h
      · exact hfar i j hi hj
    · by_cases hj : b j = 0
      · rw [sqDist_symm]
        exact hfar j i hj hi
      · obtain ⟨k,rfl,hk⟩ := hq i hi
        obtain ⟨l,rfl,hl⟩ := hq j hj
        rw [hb] at hi hj
        have hs := hsep k l (fun h => hij (congrArg e h)) hi hj
        simpa only [sqDist, hk, hl] using hs
  · have he : (∑ i, ‖a i‖^2) = ∑ j, ‖b j‖^2 := by
      refine Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) (fun i => ?_)
      · simp [hb0 i hi]
      · rw [hb]
    have hf : field (g ∘ P) a = field (g ∘ Q) b := by
      unfold field
      refine Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) (fun i => ?_)
      · simp [hb0 i hi]
      · rw [hb]
        by_cases ha : a i = 0
        · simp [ha]
        · simp [Q, hb, ha, hp]
    rw [error, error, hf, he]

/-- Apply local thinning to a fine grid or any finite initial array whose
conflict degrees are bounded. The resulting layout uses exactly n positions. -/
theorem planar_design (hm : m ≤ n) (hδ : 0 < δ) (hχ : 0 < χ)
    (d : V) (g : ℝ × ℝ → V) (hg : ∀ p, ‖g p‖ = 1) (P : Fin m → ℝ × ℝ)
    (a : Fin m → ℂ)
    (hdeg : ∀ i, (univ.filter (fun j => i ≠ j ∧ sqDist P i j < δ ^ 2)).card ≤ D) :
    ∃ (Q : Fin n → ℝ × ℝ) (b : Fin n → ℂ),
      (∀ i j, i ≠ j → δ^2 ≤ sqDist Q i j) ∧
      error χ d (g ∘ Q) b ≤ ‖field (g ∘ P) a - d‖ ^ 2 + factor D χ * ∑ i, ‖a i‖ ^ 2 := by
  let N := fun i => univ.filter (fun j => i ≠ j ∧ sqDist P i j < δ ^ 2)
  have hl (i) : i ∉ N i := by simp [N]
  have hs (i j) (hij : j ∈ N i) : i ∈ N j := by
    obtain ⟨hne,hd⟩ := (mem_filter.mp hij).2
    exact mem_filter.mpr ⟨mem_univ _, hne.symm, (sqDist_symm P j i).trans_lt hd⟩
  obtain ⟨c,hc,hcost⟩ := exists_separated N hχ hl hs hdeg d (g ∘ P) (fun i => hg (P i)) a
  have hsep (i j) (hne : i ≠ j) (hi : c i ≠ 0) (hj : c j ≠ 0) : δ^2 ≤ sqDist P i j := by
    by_contra! h
    exact (hc i j (mem_filter.mpr ⟨mem_univ _,hne,h⟩)).elim hi hj
  obtain ⟨Q,b,hQ,hb⟩ := pad hm hδ χ d g P c hsep
  exact ⟨Q,b,hQ,hb.trans_le hcost⟩

end Beamforming.Thinning
