import Lift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! A finite positive angular kernel for plane waves. -/
open Real Finset
open scoped ComplexConjugate
namespace Beamforming.Circle
noncomputable section

def dir (M : ℕ) (x : ℝ) : ℂ := (∑ j ∈ range M, phase ((j:ℝ)*x)) / M

def amp (M : ℕ) (u v : ℝ) : ℝ :=
  ‖dir M (cos u - cos v)‖ * ‖dir M (sin u - sin v)‖

def K (M : ℕ) (u v : ℝ) : ℝ := M * amp M u v ^ 4

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma phase_chord (x y : ℝ) : ‖phase x - phase y‖ = 2 * |sin ((x-y)/2)| := by
  have he : phase x - phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul, one_mul, ← phase_add, sub_add_cancel]
  rw [he, norm_mul, phase_unit, mul_one, phase, mul_comm,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, show |(2:ℝ)| = 2 by norm_num]

lemma phase_lip (x y : ℝ) : ‖phase x - phase y‖ ≤ |x-y| := by
  rw [phase_chord]
  have h := Real.abs_sin_le_abs (x := (x-y)/2)
  rw [abs_div, show |(2:ℝ)| = 2 by norm_num] at h
  linarith

lemma phase_lower (x y : ℝ) (h : |x-y| ≤ π) : |x-y| ≤ 2 * ‖phase x - phase y‖ := by
  rw [phase_chord]
  have hh := Real.mul_abs_le_abs_sin (x := (x-y)/2) (by
    rw [abs_div,show |(2:ℝ)| = 2 by norm_num]; linarith)
  rw [abs_div,show |(2:ℝ)| = 2 by norm_num] at hh
  have hp : (1:ℝ)/2 ≤ 2 / π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  nlinarith [mul_le_mul_of_nonneg_right hp (abs_nonneg (x-y))]

lemma dir_bd (M : ℕ) (x : ℝ) : ‖dir M x‖ ≤ 1 := by
  unfold dir
  rw [norm_div, Complex.norm_natCast]
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg M)
  exact (norm_sum_le _ _).trans (by simp [phase_unit])

lemma dir_lip {M : ℕ} (hM : 0 < M) (x y : ℝ) :
    |‖dir M x‖ - ‖dir M y‖| ≤ M * |x-y| := by
  apply (abs_norm_sub_norm_le _ _).trans
  unfold dir
  rw [← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range M, (M:ℝ)*|x-y| := by
      apply sum_le_sum
      intro j hj
      apply (phase_lip _ _).trans
      rw [← mul_sub,abs_mul,Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hj).le) (abs_nonneg _)
    _ = _ := by simp; ring

lemma dir_zero {M : ℕ} (hM : 0 < M) : dir M 0 = 1 := by
  simp [dir, phase, hM.ne']

lemma phase_pow (x : ℝ) (n : ℕ) : phase x ^ n = phase (n*x) := by
  induction n with
  | zero => simp [phase]
  | succ n ih => rw [pow_succ, ih, ← phase_add, Nat.cast_succ,add_mul,one_mul]

lemma dir_decay {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : |x| ≤ 2) :
    (M:ℝ) * |x| * ‖dir M x‖ ≤ 4 := by
  have hx' : |x| ≤ 2 * ‖phase x - 1‖ := by
    simpa [show phase 0 = 1 by simp [phase]] using
      phase_lower x 0 (by rw [sub_zero]; linarith [Real.pi_gt_three])
  have h : (M:ℝ) * ‖dir M x‖ * ‖phase x - 1‖ ≤ 2 := by
    unfold dir
    rw [norm_div, Complex.norm_natCast, mul_div_cancel₀ _ (by positivity : (M:ℝ) ≠ 0),
      ← norm_mul]
    simp_rw [← phase_pow]
    rw [geom_sum_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_pow, phase_unit, one_pow,norm_one];norm_num)
  calc
    _ ≤ M * (2 * ‖phase x - 1‖) * ‖dir M x‖ := by gcongr
    _ = 2 * (M * ‖dir M x‖ * ‖phase x - 1‖) := by ring
    _ ≤ 4 := by linarith

lemma amp_bd (M : ℕ) (u v : ℝ) : 0 ≤ amp M u v ∧ amp M u v ≤ 1 :=
  ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _), mul_le_one₀ (dir_bd _ _) (norm_nonneg _) (dir_bd _ _)⟩

lemma chord_upper (x y : ℝ) :
    ‖phase x - phase y‖ ≤ |cos x - cos y| + |sin x - sin y| := by
  have he : phase x - phase y =
      ((cos x - cos y:ℝ):ℂ) + ((sin x - sin y:ℝ):ℂ) * Complex.I := by
    simp only [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_sub]; ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]

lemma amp_decay {M : ℕ} (hM : 0 < M) (u v : ℝ) :
    (M:ℝ) * ‖phase u - phase v‖ * amp M u v ≤ 8 := by
  let x := cos u - cos v
  let y := sin u - sin v
  have hx := dir_decay hM (x := x) (by
    exact (abs_sub _ _).trans (by linarith [abs_cos_le_one u,abs_cos_le_one v]))
  have hy := dir_decay hM (x := y) (by
    exact (abs_sub _ _).trans (by linarith [abs_sin_le_one u,abs_sin_le_one v]))
  have h1 := mul_le_mul_of_nonneg_right hx (norm_nonneg (dir M y))
  have h2 := mul_le_mul_of_nonneg_right hy (norm_nonneg (dir M x))
  have hu : ‖phase u - phase v‖ ≤ |x| + |y| := chord_upper _ _
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg M))
    (amp_bd M u v).1).trans
  change (M:ℝ) * (|x|+|y|) * (‖dir M x‖*‖dir M y‖) ≤ 8
  linarith only [h1,h2,dir_bd M x,dir_bd M y]

end
end Beamforming.Circle
