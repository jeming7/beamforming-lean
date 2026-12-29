import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The coherent objective (1), for any complex inner product space of fields.
We take the deterministic problem after marginalizing the random errors.
The proofs do not assume existence of a minimizing layout or an inverse Gram matrix. -/
open scoped InnerProductSpace
namespace Beamforming

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}

noncomputable def field (g : Fin n → V) (a : Fin n → ℂ) : V :=
  ∑ i, a i • g i

noncomputable def error (χ : ℝ) (d : V) (g : Fin n → V) (a : Fin n → ℂ) : ℝ :=
  ‖field g a - d‖ ^ 2 + (∑ i, ‖a i‖ ^ 2) / χ

noncomputable def power (z g : V) : ℝ := ‖⟪g, z⟫_ℂ‖ ^ 2

def attainable {L : Type*} (χ : ℝ) (d : V) (ok : L → Prop)
    (g : L → Fin n → V) : Set ℝ :=
  {r | ∃ X, ok X ∧ ∃ a, error χ d (g X) a = r}

noncomputable def optimum {L : Type*} (χ : ℝ) (d : V) (ok : L → Prop)
    (g : L → Fin n → V) : ℝ := sInf (attainable χ d ok g)

theorem error_nonneg {χ : ℝ} (hc : 0 < χ) (d : V) (g : Fin n → V) (a : Fin n → ℂ) :
    0 ≤ error χ d g a := by
  unfold error
  positivity

private theorem young {χ : ℝ} (hc : 0 < χ) (s u v : ℝ) :
    2*s*(u*v) ≤ u^2/χ + s^2*χ*v^2 := by
  have h : 0 ≤ (u - s*χ*v)^2 / χ := div_nonneg (sq_nonneg _) hc.le
  have e : (u - s*χ*v)^2 / χ = u^2/χ + s^2*χ*v^2 - 2*s*(u*v) := by
    field_simp
    ring
  linarith

/-- The dual estimate before optimization of the scalar multiplier. -/
theorem quadratic_test {χ : ℝ} (hc : 0 < χ) (d z : V) (g : Fin n → V)
    (a : Fin n → ℂ) {s : ℝ} (hs : 0 ≤ s) :
    2*s*‖⟪z,d⟫_ℂ‖ ≤ error χ d g a + s^2*(‖z‖^2 + χ*∑ i, power z (g i)) := by
  have hpair : ‖⟪z,d⟫_ℂ‖ ≤ ‖z‖*‖field g a - d‖ + ∑ i, ‖a i‖*‖⟪g i,z⟫_ℂ‖ := by
    calc
      _ = ‖⟪z,d-field g a⟫_ℂ + ⟪z,field g a⟫_ℂ‖ := by rw [inner_sub_right, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        (by rw [norm_sub_rev (field g a) d]; exact norm_inner_le_norm _ _)
        (by
          rw [field, inner_sum]
          apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro i _
          rw [inner_smul_right, Complex.norm_mul, norm_inner_symm z (g i)]))
  have hweights := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ =>
    young hc s ‖a i‖ ‖⟪g i,z⟫_ℂ‖
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hweights
  have h := mul_le_mul_of_nonneg_left hpair (show 0 ≤ 2*s by positivity)
  unfold error power
  linarith only [h, hweights, sq_nonneg (‖field g a - d‖ - s*‖z‖)]

/-- Equation (3) with any certified upper bound on collected power. -/
theorem dual_bound {χ M : ℝ} (hc : 0 < χ) (d z : V) (hz : z ≠ 0)
    (g : Fin n → V) (a : Fin n → ℂ) (hp : ∑ i, power z (g i) ≤ M) :
    ‖⟪z,d⟫_ℂ‖ ^ 2 / (‖z‖^2 + χ*M) ≤ error χ d g a := by
  have hm : 0 ≤ M := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) hp
  let D := ‖z‖^2 + χ*M
  have hD : 0 < D := by unfold D; have := norm_pos_iff.mpr hz; positivity
  let s := ‖⟪z,d⟫_ℂ‖ / D
  have h := quadratic_test hc d z g a (show 0 ≤ s by unfold s; positivity)
  have h' : ‖z‖^2 + χ*∑ i, power z (g i) ≤ D :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hp hc.le)
  have hs : 2*s*‖⟪z,d⟫_ℂ‖ ≤ error χ d g a + s^2*D :=
    h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h' (sq_nonneg _)))
  change ‖⟪z,d⟫_ℂ‖^2 / D ≤ _
  have hcalc : ‖⟪z,d⟫_ℂ‖^2 / D = 2*s*‖⟪z,d⟫_ℂ‖ - s^2*D := by
    unfold s
    field_simp
    ring
  rw [hcalc]
  exact sub_le_iff_le_add.mpr hs

/-- Infimum over all designs. Only the upper endpoint uses the witness (X,a). -/
theorem interval {L : Type*} {χ M : ℝ} (hc : 0 < χ) (d z : V) (hz : z ≠ 0)
    (ok : L → Prop) (g : L → Fin n → V) (hp : ∀ Y, ok Y → ∑ i, power z (g Y i) ≤ M)
    (X : L) (hX : ok X) (a : Fin n → ℂ) :
    ‖⟪z,d⟫_ℂ‖ ^ 2 / (‖z‖^2 + χ*M) ≤ optimum χ d ok g ∧
    optimum χ d ok g ≤ error χ d (g X) a := by
  have hw : error χ d (g X) a ∈ attainable χ d ok g := ⟨X,hX,a,rfl⟩
  constructor
  · apply le_csInf ⟨_,hw⟩
    rintro _ ⟨Y,hY,b,rfl⟩
    exact dual_bound hc d z hz (g Y) b (hp Y hY)
  · apply csInf_le _ hw
    refine ⟨0, ?_⟩
    rintro _ ⟨Y,_,b,rfl⟩
    exact error_nonneg hc d (g Y) b

end Beamforming
