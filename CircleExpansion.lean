import CircleFilter
import Angular
import Mathlib.Algebra.BigOperators.Fin

/-! Coefficient bounds and finite lattice expansion of the angular kernel. -/
open Real Finset
open scoped ComplexConjugate
namespace Beamforming.Circle
open Angular
noncomputable section

abbrev Ix (M : ℕ) := Fin (4*M+1)
abbrev Quad (M : ℕ) := Fin M × Fin M × Fin M × Fin M
abbrev Grid (M : ℕ) := Ix M × Ix M

variable {M : ℕ}
def shift (p : Quad M) : Ix M :=
  ⟨p.1.val + p.2.1.val + (M-p.2.2.1.val) + (M-p.2.2.2.val), by omega⟩
def freq (l : Ix M) : ℝ := l.val - 2*(M:ℝ)
def fiber (l : Ix M) : Finset (Quad M) := univ.filter (fun p => shift p = l)
def wt (l : Ix M) : ℝ := (fiber l).card / (M:ℝ)^4
def coeff (p : Grid M) : ℝ := M * wt p.1 * wt p.2
def site (q : ℝ) (p : Grid M) : ℝ × ℝ := (freq p.1 / q, freq p.2 / q)

lemma fiber_card (l : Ix M) : (fiber l).card ≤ M^3 := by
  have hinj : Set.InjOn (Prod.snd : Quad M → _) (fiber l) := by
    rintro ⟨a,b,c,d⟩ hx ⟨a',b',c',d'⟩ hy he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    have e := congrArg Fin.val (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm)
    simp only [shift] at e
    have ha : a = a' := Fin.ext (by omega)
    rw [ha]
  rw [← card_image_of_injOn hinj]
  apply (card_le_univ _).trans
  simp [Fintype.card_prod]
  exact le_of_eq (by ring)

lemma wt_bd (hM : 0 < M) (l : Ix M) : 0 ≤ wt l ∧ wt l ≤ 1 / (M:ℝ) := by
  unfold wt
  constructor
  · positivity
  have h : ((fiber l).card:ℝ) ≤ (M:ℝ)^3 := by exact_mod_cast fiber_card l
  calc
    _ ≤ (M:ℝ)^3 / (M:ℝ)^4 := by gcongr
    _ = _ := by field_simp

lemma coeff_bd (hM : 0 < M) (p : Grid M) : 0 ≤ coeff p ∧ coeff p ≤ 1 / (M:ℝ) := by
  obtain ⟨ha,hb⟩ := wt_bd hM p.1
  obtain ⟨hc,hd⟩ := wt_bd hM p.2
  unfold coeff
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (M:ℝ) * (1/M) * (1/M) := by gcongr
    _ = _ := by field_simp

lemma phase_neg (t : ℝ) : conj (phase t) = phase (-t) := by
  simp [phase, ← Complex.exp_conj]

lemma freq_shift (p : Quad M) :
    freq (shift p) = (p.1.val:ℝ) + p.2.1.val - p.2.2.1.val - p.2.2.2.val := by
  unfold freq shift
  simp only [Nat.cast_add, Nat.cast_sub (le_of_lt (Fin.isLt _))]
  ring

lemma scalar_expansion (M : ℕ) (x : ℝ) :
    ((‖dir M x‖ ^ 4 : ℝ):ℂ) = ∑ l : Ix M, (wt l:ℂ) * phase (freq l * x) := by
  let A := fun i : Fin M => phase ((i.val:ℝ)*x)
  have e : dir M x = (∑ i, A i) / M := by
    unfold dir A
    rw [Fin.sum_univ_eq_sum_range (fun i => phase ((i:ℝ)*x))]
  have h0 : ((‖dir M x‖ ^ 4 : ℝ):ℂ) =
      dir M x * (dir M x * (conj (dir M x) * conj (dir M x))) := by
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul, ← Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, ← Complex.mul_conj]
    ring
  rw [h0,e,map_div₀,map_sum,map_natCast]
  calc
    _ = ((∑ i, A i) * ((∑ i, A i) *
        ((∑ i, conj (A i)) * (∑ i, conj (A i))))) / (M:ℂ)^4 := by ring
    _ = (∑ p : Quad M, phase (freq (shift p) * x)) / (M:ℂ)^4 := by
      congr 1
      simp only [Finset.sum_mul]
      simp only [Quad,Fintype.sum_prod_type, Finset.mul_sum,
        A,phase_neg,← phase_add, freq_shift]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro d _
      congr 1
      ring
    _ = _ := by
      rw [← Finset.sum_fiberwise univ shift (fun p => phase (freq (shift p)*x)),
        Finset.sum_div]
      apply sum_congr rfl
      intro l _
      have es : (∑ p ∈ fiber l, phase (freq (shift p)*x)) =
          (fiber l).card • phase (freq l*x) := by
        rw [← sum_const]
        exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
      change (∑ p ∈ fiber l, phase (freq (shift p)*x)) / _ = _
      rw [es, nsmul_eq_mul, wt,Complex.ofReal_div,Complex.ofReal_pow,
        Complex.ofReal_natCast,Complex.ofReal_natCast]
      ring

lemma expansion (M : ℕ) {q : ℝ} (hq : 0 < q) (u v : ℝ) :
    (K M u v:ℂ) = ∑ p : Grid M, (coeff p:ℂ) *
      (planar q (site q p) u * conj (planar q (site q p) v)) := by
  unfold K amp
  rw [mul_pow,Complex.ofReal_mul,Complex.ofReal_mul,scalar_expansion,scalar_expansion]
  simp only [Finset.sum_mul]
  simp only [Grid, Fintype.sum_prod_type, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [coeff,site,planar,projection,Complex.ofReal_mul,Complex.ofReal_natCast,phase_neg,
    ← phase_add]
  rw [show q * (freq i / q * cos u + freq j / q * sin u) +
        -(q * (freq i / q * cos v + freq j / q * sin v)) =
        freq i*(cos u-cos v) + freq j*(sin u-sin v) by field_simp; ring,phase_add]
  ring

end
end Beamforming.Circle
