import CircleExpansion

/-!
# Coefficient energy of the finite angular expansion

The quadratic form of the realized field is exactly the weighted sum of
squared correlations. The pointwise coefficient bound converts it into
a bound on the energy of the design. Only a residual estimate is needed.
-/
open MeasureTheory Finset
open scoped InnerProductSpace
namespace Beamforming.Circle
open Angular

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

noncomputable def weights (M : ℕ) (q : ℝ) (f : Lp ℂ 2 μ) (i : Grid M) : ℂ :=
  (coeff i : ℂ) * ⟪planarL2 μ q (site q i), f⟫_ℂ

theorem field_pairing (M : ℕ) (q : ℝ) (f : Lp ℂ 2 μ) :
    ⟪f, ∑ i, weights M q f i • planarL2 μ q (site q i)⟫_ℂ =
      ((∑ i : Grid M, coeff i * ‖⟪planarL2 μ q (site q i), f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_sum, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [inner_smul_right, weights, mul_assoc, ← inner_conj_symm f (planarL2 μ q (site q i)),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]

theorem weights_energy {M : ℕ} {A F : ℝ} (hM : 0 < M) (q : ℝ) (f d : Lp ℂ 2 μ)
    (hF : ‖f‖ ≤ F) (hA : 0 ≤ A)
    (hres : ‖(∑ i, weights M q f i • planarL2 μ q (site q i)) - d‖^2 ≤ A / (M : ℝ)) :
    ∑ i, ‖weights M q f i‖^2 ≤ F * (Real.sqrt A + ‖d‖) / (M : ℝ) := by
  let Y := ∑ i, weights M q f i • planarL2 μ q (site q i)
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hr : ‖Y - d‖^2 ≤ A := hres.trans (div_le_self hA hm)
  have hy : ‖Y‖ ≤ Real.sqrt A + ‖d‖ := by
    calc
      _ = ‖(Y - d) + d‖ := by rw [sub_add_cancel]
      _ ≤ ‖Y - d‖ + ‖d‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_left ((Real.sq_le hA).mp hr).2 _
  have hp : ‖⟪f,Y⟫_ℂ‖ ≤ F * (Real.sqrt A + ‖d‖) :=
    (norm_inner_le_norm f Y).trans (mul_le_mul hF hy (norm_nonneg _) ((norm_nonneg _).trans hF))
  unfold Y at hp
  rw [field_pairing, Complex.norm_real, Real.norm_eq_abs] at hp
  refine le_trans ?_ (div_le_div_of_nonneg_right ((le_abs_self _).trans hp) (Nat.cast_nonneg M))
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨h0,h1⟩ := coeff_bd hM i
  rw [weights, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, mul_pow]
  have hb : coeff i ^ 2 ≤ coeff i / (M : ℝ) := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left h1 h0).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans_eq (by ring)

end Beamforming.Circle
