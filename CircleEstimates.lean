import CircleFilter
open Real
namespace Beamforming.Circle
noncomputable section
variable {M : ℕ}

def chord (u v : ℝ) : ℝ := ‖phase u - phase v‖
def env (M : ℕ) (t : ℝ) := (M:ℝ) / (1 + M * |t|)^2

@[simp] lemma re_phase (x : ℝ) : (phase x).re = cos x := by
  rw [phase,Complex.exp_mul_I, ← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_im, Complex.I_re,Complex.ofReal_re,Complex.ofReal_im]; ring
@[simp] lemma im_phase (x : ℝ) : (phase x).im = sin x := by
  rw [phase,Complex.exp_mul_I, ← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re,Complex.ofReal_re,Complex.ofReal_im]; ring

lemma diff_product {x y a b : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx' : x ≤ 1) (hb' : b ≤ 1) : |x*y-a*b| ≤ |y-b|+|x-a| := by
  rw [show x*y-a*b = x*(y-b)+(x-a)*b by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hb]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hx')
    (mul_le_of_le_one_right (abs_nonneg _) hb')

lemma joint (u v t : ℝ) :
    ‖(phase u - phase (u+t)) - (phase v - phase (v+t))‖ ≤ chord u v * |t| := by
  rw [phase_add,phase_add,show phase u - phase u * phase t - (phase v - phase v * phase t) =
      (phase u-phase v) * (1-phase t) by ring,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_sub_rev]
  simpa [show phase 0 = 1 by simp [phase]] using phase_lip t 0

lemma amp_shift (hM : 0 < M) (u v t : ℝ) :
    |amp M u (u+t) - amp M v (v+t)| ≤ 2 * M * (chord u v * |t|) := by
  have h := joint u v t
  have ha := (Complex.abs_re_le_norm _).trans h
  have hb := (Complex.abs_im_le_norm _).trans h
  simp only [Complex.sub_re,Complex.sub_im,re_phase,im_phase] at ha hb
  unfold amp
  apply (diff_product (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (dir_bd _ _) (dir_bd _ _)).trans
  rw [two_mul,add_mul]
  exact add_le_add ((dir_lip hM _ _).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
    ((dir_lip hM _ _).trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)))

lemma amp_env (hM : 0 < M) (u t : ℝ) (ht : |t| ≤ π) :
    (1+M*|t|) * amp M u (u+t) ≤ 17 := by
  have hh := phase_lower u (u+t) (by simpa using ht)
  rw [show u-(u+t) = -t by ring,abs_neg] at hh
  have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg M))
    (amp_bd M u (u+t)).1
  linarith only [hi, (amp_bd M u (u+t)).2,amp_decay hM u (u+t)]

lemma K_nonneg (M : ℕ) (u v : ℝ) : 0 ≤ K M u v := by unfold K; positivity

lemma K_env (hM : 0 < M) (u t : ℝ) (ht : |t| ≤ π) :
    K M u (u+t) ≤ 289 * env M t := by
  have hs := amp_env hM u t ht
  obtain ⟨hp,hb⟩ := amp_bd M u (u+t)
  have h2 := pow_le_pow_left₀ (mul_nonneg (by positivity) hp) hs 2
  have h4 : amp M u (u+t)^4 ≤ amp M u (u+t)^2 := pow_le_pow_of_le_one hp hb (by decide)
  unfold K env
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (M:ℝ) * ((1+M*|t|)*amp M u (u+t))^2 := by
      rw [mul_pow]
      nlinarith only [mul_le_mul_of_nonneg_left h4
        (show (0:ℝ) ≤ M * (1+M*|t|)^2 by positivity)]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)]

lemma K_chord (hM : 0 < M) (u v : ℝ) :
    M * K M u v * (chord u v)^2 ≤ 64 := by
  obtain ⟨hp,hb⟩ := amp_bd M u v
  have h4 : amp M u v^4 ≤ amp M u v^2 := pow_le_pow_of_le_one hp hb (by decide)
  have h2 := pow_le_pow_left₀ (mul_nonneg (by positivity) hp) (amp_decay hM u v) 2
  unfold K chord
  linarith only [h2,mul_le_mul_of_nonneg_left h4
    (show (0:ℝ) ≤ (M:ℝ)^2*‖phase u-phase v‖^2 by positivity)]

lemma K_small (hM : 0 < M) (u t : ℝ) (ht : |t| ≤ 1/(2*(M:ℝ))) :
    (M:ℝ) / 256 ≤ K M u (u+t) := by
  have h (x : ℝ) (hx : |x| ≤ |t|) : 1/2 ≤ ‖dir M x‖ := by
    have h1 := dir_lip hM x 0
    rw [dir_zero hM,norm_one,sub_zero] at h1
    have h2 := (le_div_iff₀ (by positivity : 0 < 2*(M:ℝ))).mp (hx.trans ht)
    linarith [(abs_le.mp h1).1]
  have hc := h _ (show |cos u - cos (u+t)| ≤ |t| by simpa using abs_cos_sub_cos_le u (u+t))
  have hs := h _ (show |sin u - sin (u+t)| ≤ |t| by simpa using abs_sin_sub_sin_le u (u+t))
  have ha : (1:ℝ)/4 ≤ amp M u (u+t) := by
    unfold amp
    convert mul_le_mul hc hs (by norm_num) (norm_nonneg _) using 1
    norm_num
  unfold K
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ha 4)
    (Nat.cast_nonneg M)]

lemma fourth_diff {a b A : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ A) (hb' : b ≤ A) :
    |a^4-b^4| ≤ |a-b| * (4*A^3) := by
  rw [show a^4-b^4 = (a-b)*((a+b)*(a^2+b^2)) by ring,abs_mul,abs_of_nonneg
    (show 0 ≤ (a+b)*(a^2+b^2) by positivity)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ (A+A)*(A^2+A^2) := by gcongr; linarith
    _ = _ := by ring

lemma K_shift (hM : 0 < M) (u v t : ℝ) (ht : |t| ≤ π) :
    |K M u (u+t) - K M v (v+t)| ≤ 39304 * chord u v * env M t := by
  have hB (a : ℝ) : amp M a (a+t) ≤ 17 / (1+M*|t|) :=
    (le_div_iff₀' (by positivity : 0 < 1+(M:ℝ)*|t|)).mpr (amp_env hM _ _ ht)
  have hq := fourth_diff (amp_bd M u (u+t)).1 (amp_bd M v (v+t)).1 (hB u) (hB v)
  have hm := mul_le_mul_of_nonneg_right (amp_shift hM u v t)
    (by positivity : 0 ≤ 4*((17:ℝ)/(1+M*|t|))^3)
  have hc : 0 ≤ chord u v := norm_nonneg _
  unfold K env
  rw [← mul_sub,abs_mul,Nat.abs_cast]
  apply (mul_le_mul_of_nonneg_left (hq.trans hm) (Nat.cast_nonneg M)).trans
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hc]

end
end Beamforming.Circle
