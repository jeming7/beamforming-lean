import Packing

/-!
# Uniform control near the singularity of a scaled power envelope

For a finite set of radii u with counting function bounded by K rᵐ,
the sum of C u^(1-m) inside radius r is O(r). The induction splits at
half the largest radius still present. Taking u = 1 + ‖x‖ retains the
bounded physical field at x = 0 and never evaluates a singular weight there.
-/
open Finset
namespace Beamforming.Packing
noncomputable section

variable {m : ℕ} {C K δ ν : ℝ}

private theorem annular_sum {I : Type*} (hm : 0 < m) (hC : 0 < C) (hK : 0 < K)
    (u p : I → ℝ) (hu : ∀ i, 0 < u i) (hp : ∀ i, p i ≤ C / (u i)^(m-1))
    (hcount : ∀ (A : Finset I) (r : ℝ), 0 < r → (∀ i ∈ A, u i ≤ r) →
        (A.card : ℝ) ≤ K * r^m) (S : Finset I) :
    ∀ r : ℝ, 0 < r → (∀ i ∈ S, u i ≤ r) →
      ∑ i ∈ S, p i ≤ 2*K*C*2^(m-1)*r := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro r hr hS
    rcases S.eq_empty_or_nonempty with rfl | hs
    · rw [sum_empty]; positivity
    obtain ⟨j,hj,hmax⟩ := S.exists_max_image u hs
    let t := u j
    have ht : 0 < t := hu j
    have htr : t ≤ r := hS j hj
    let L := fun i => u i ≤ t / 2
    have hlt : S.filter L ⊂ S := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      exact (not_le.mpr (half_lt_self ht)) (mem_filter.mp (h hj)).2
    have hlo := ih _ hlt (t/2) (half_pos ht) (fun i hi => (mem_filter.mp hi).2)
    let H := S.filter fun i => ¬L i
    have hi : ∑ i ∈ H, p i ≤ K*C*2^(m-1)*t := by
      have hh := hcount H t ht (fun i h => hmax i (mem_filter.mp h).1)
      calc
        _ ≤ ∑ _i ∈ H, C / (t / 2)^(m-1) := by
          apply sum_le_sum
          intro i h
          have he : t / 2 ≤ u i := (lt_of_not_ge (mem_filter.mp h).2).le
          exact (hp i).trans (div_le_div_of_nonneg_left hC.le (by positivity)
            (pow_le_pow_left₀ (half_pos ht).le he _))
        _ ≤ K*t^m * (C / (t / 2)^(m-1)) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hh (by positivity)
        _ = _ := by
          rw [div_pow, ← pow_sub_one_mul hm.ne' t]
          field_simp
    rw [← sum_filter_add_sum_filter_not S L]
    apply le_trans (add_le_add hlo hi)
    have h := mul_le_mul_of_nonneg_left htr (show 0 ≤ 2*K*C*2^(m-1) by positivity)
    linarith only [h]

def innerConstant (m : ℕ) (C δ ν : ℝ) := 2 * (ν * (2+δ)^m) * C * 2^(m-1)

theorem origin_sum (hm : 0 < m) (hδ : 0 < δ) (hν : 0 < ν) (hC : 0 < C)
    (pack : PeriodicBound m δ ν) {I : Type} {X : I → Vec m} (sep : Spaced δ X)
    {P : Vec m → ℝ} (hp : ∀ x, P x ≤ C / (1+‖x‖)^(m-1))
    (S : Finset I) {r : ℝ} (hr : 0 ≤ r) (hS : ∀ i ∈ S, ‖X i‖ ≤ r) :
    ∑ i ∈ S, P (X i) ≤ innerConstant m C δ ν * (1+r) := by
  refine annular_sum hm hC (show 0 < ν*(2+δ)^m by positivity)
    (fun i => 1 + ‖X i‖) (fun i => P (X i)) (fun i => by positivity)
    (fun i => hp _) ?_ S (1+r) (by positivity) (fun i hi => add_le_add_right (hS i hi) 1)
  intro A t ht hA
  rcases A.eq_empty_or_nonempty with rfl | h
  · rw [card_empty, Nat.cast_zero]; positivity
  obtain ⟨i,hi⟩ := h
  have ht1 : 1 ≤ t := (le_add_of_nonneg_right (norm_nonneg (X i))).trans (hA i hi)
  have hlocal : ∀ i ∈ A, ∀ j ∈ A, ∀ k, |X i k - X j k| ≤ 2*t := by
    intro i hi j hj k
    rw [← Real.dist_eq]
    apply (dist_le_pi_dist _ _ _).trans
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith only [hA i hi,hA j hj])
  have h0 := local_count pack hδ sep A (show 0 ≤ 2*t by positivity) hlocal
  rw [mul_assoc, ← mul_pow]
  exact h0.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left ht1 hδ.le]) _) hν.le)

end
end Beamforming.Packing
