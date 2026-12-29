import ThinningBits

/-!
# Spacing by sampling local independent decisions

Expanding the expected residual in the underlying real inner product space
cancels the linear terms by unbiasedness. Only pairs that use a common bit
can contribute to the excess quadratic loss. The result is a deterministic
choice of coefficients for any unit complex responses.
-/
open Finset
open scoped BigOperators InnerProductSpace

namespace Beamforming.Thinning

variable {n D : ℕ} (N : Fin n → Finset (Fin n))

/-- Sum over all dependent pairs, counting each orientation. -/
private theorem dependent_sum (hsym : ∀ i j, j ∈ N i → i ∈ N j)
    (hdeg : ∀ i, (N i).card ≤ D) (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∑ i, ∑ j ∈ near N i, (u i + u j) / 2 ≤ (1 + (D : ℝ)^2) * ∑ i, u i := by
  have hrev : ∑ i, ∑ j ∈ near N i, u j = ∑ i, ∑ _j ∈ near N i, u i := by
    simp only [near, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [disjoint_comm]
  have hbound : ∑ i, ∑ _j ∈ near N i, u i ≤ (1 + (D : ℝ)^2) * ∑ i, u i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hu i)
    exact_mod_cast card_near N hsym hdeg i
  simp only [← sum_div, sum_add_distrib, hrev]
  linarith

section RealSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem residual_sq (v : Fin n → F) (d : F) (u : Fin n → ℝ) :
    ‖(∑ i, u i • v i) - d‖ ^ 2 =
      (∑ i, ∑ j, u i * u j * ⟪v i, v j⟫_ℝ) - 2 * (∑ i, u i * ⟪v i, d⟫_ℝ) + ‖d‖ ^ 2 := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  simp only [real_inner_comm]

private theorem mean_residual (v : Fin n → F) (d : F) :
    (𝔼 ω, ‖(∑ i, multiplier N i ω • v i) - d‖ ^ 2) =
    ‖(∑ i, v i) - d‖ ^ 2 +
      ∑ i, ∑ j, ((𝔼 ω, multiplier N i ω * multiplier N j ω) - 1) * ⟪v i,v j⟫_ℝ := by
  have hd := residual_sq v d (fun _ => 1)
  simp only [one_smul, one_mul] at hd
  simp only [residual_sq, expect_add_distrib, expect_sub_distrib, ← mul_expect,
    expect_sum_comm, ← expect_mul, unbiased, Fintype.expect_const, hd, sub_mul, one_mul,
    sum_sub_distrib]
  ring

private theorem residual_bound (hsym : ∀ i j, j ∈ N i → i ∈ N j)
    (hdeg : ∀ i, (N i).card ≤ D) (v : Fin n → F) (d : F) :
    (𝔼 ω, ‖(∑ i, multiplier N i ω • v i) - d‖ ^ 2) ≤
      ‖(∑ i, v i) - d‖ ^ 2 + 2^(D+1) * (1 + (D : ℝ)^2) * ∑ i, ‖v i‖^2 := by
  rw [mean_residual, mul_assoc ((2 : ℝ) ^ (D + 1))]
  apply add_le_add_right
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (dependent_sum N hsym hdeg (fun i => ‖v i‖^2) (fun _ => sq_nonneg _)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_subset (subset_univ (near N i)) (fun j _ hj => by
    rw [disjoint_moment N i j hj, sub_self, zero_mul]), mul_sum]
  refine sum_le_sum (fun j _ => (le_abs_self _).trans ?_)
  rw [abs_mul]
  apply mul_le_mul (covariance_le N hdeg i j) _ (abs_nonneg _) (by positivity)
  exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)])

end RealSpace

noncomputable def factor (D : ℕ) (χ : ℝ) : ℝ :=
  (2 : ℝ) ^ (D+1) * (1 + (D:ℝ)^2) + 2^(D+1) / χ

theorem factor_pos {χ : ℝ} (hχ : 0 < χ) (D : ℕ) : 0 < factor D χ := by
  unfold factor
  positivity

private noncomputable def coeff (a : Fin n → ℂ) (ω : Fin n → Bool) (i : Fin n) : ℂ :=
  (multiplier N i ω : ℂ) * a i

private theorem energy_bound (hdeg : ∀ i, (N i).card ≤ D) (a : Fin n → ℂ) :
    (𝔼 ω, ∑ i, ‖coeff N a ω i‖^2) ≤ 2^(D+1) * ∑ i, ‖a i‖^2 := by
  rw [expect_sum_comm, mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  have hn (ω) : ‖coeff N a ω i‖^2 = multiplier N i ω * multiplier N i ω * ‖a i‖^2 := by
    rw [coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (multiplier_nonneg N i ω), mul_pow, sq (multiplier N i ω)]
  simp only [hn, ← expect_mul]
  exact mul_le_mul_of_nonneg_right (moment_le N hdeg i i) (sq_nonneg _)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {χ : ℝ}

private theorem expected_bound (hχ : 0 < χ) (hsym : ∀ i j, j ∈ N i → i ∈ N j)
    (hdeg : ∀ i, (N i).card ≤ D) (d : V) (g : Fin n → V) (hg : ∀ i, ‖g i‖ = 1)
    (a : Fin n → ℂ) :
    (𝔼 ω, error χ d g (coeff N a ω)) ≤
      ‖field g a - d‖ ^ 2 + factor D χ * ∑ i, ‖a i‖ ^ 2 := by
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  have hr := residual_bound N hsym hdeg (fun i => a i • g i) d
  have he (ω) : field g (coeff N a ω) =
      ∑ i, multiplier N i ω • (a i • g i) := by
    unfold field
    refine sum_congr rfl (fun i _ => ?_)
    rw [coeff, mul_smul]
    rfl
  simp only [norm_smul, hg, mul_one] at hr
  unfold error
  rw [expect_add_distrib, ← expect_div, factor, add_mul, ← add_assoc]
  simp only [he]
  apply add_le_add hr
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (energy_bound N hdeg a) hχ.le

/-- A deterministic choice of reweighted coefficients has separated support.
The bound is independent of the number of vertices. -/
theorem exists_separated (hχ : 0 < χ) (hloop : ∀ i, i ∉ N i)
    (hsym : ∀ i j, j ∈ N i → i ∈ N j)
    (hdeg : ∀ i, (N i).card ≤ D) (d : V) (g : Fin n → V) (hg : ∀ i, ‖g i‖ = 1)
    (a : Fin n → ℂ) :
    ∃ b : Fin n → ℂ, (∀ i j, j ∈ N i → b i = 0 ∨ b j = 0) ∧
      error χ d g b ≤ ‖field g a - d‖ ^ 2 + factor D χ * ∑ i, ‖a i‖ ^ 2 := by
  obtain ⟨ω, _, hω⟩ := exists_min_image univ (fun ω => error χ d g (coeff N a ω))
    univ_nonempty
  refine ⟨coeff N a ω, ?_, (le_expect univ_nonempty hω).trans
    (expected_bound N hχ hsym hdeg d g hg a)⟩
  intro i j hij
  rcases exclusive N hloop i j hij ω with h | h
  · left; simp [coeff, h]
  · right; simp [coeff, h]

end Beamforming.Thinning
