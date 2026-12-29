import Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Local random thinning of a bounded-degree graph

At each vertex the bit must be true and each neighbor's bit false.
The product defining the multiplier is either zero or the reciprocal
of the retention probability. All expectations are finite averages.
-/
open Finset
open scoped BigOperators

namespace Beamforming.Thinning

variable {n D : ℕ} (N : Fin n → Finset (Fin n))

def scope (i : Fin n) : Finset (Fin n) := insert i (N i)

def near (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => ¬Disjoint (scope N i) (scope N j)

theorem near_symm (i j : Fin n) : j ∈ near N i ↔ i ∈ near N j := by
  simp only [near, mem_filter, mem_univ, true_and, disjoint_comm]

/-- The number of vertices whose decisions share any of the same bits. -/
theorem card_near (hsym : ∀ i j, j ∈ N i → i ∈ N j)
    (hdeg : ∀ i, (N i).card ≤ D) (i : Fin n) :
    (near N i).card ≤ 1 + D ^ 2 := by
  let T := fun j => insert j ((N j).erase i)
  have hT (j : Fin n) (hj : j ∈ N i) : (T j).card ≤ D := by
    apply (card_insert_le _ _).trans
    rw [card_erase_of_mem (hsym i j hj)]
    have hp := card_pos.mpr ⟨i, hsym i j hj⟩
    have := hdeg j
    omega
  have hsub : near N i ⊆ insert i ((N i).biUnion T) := by
    intro j hj
    obtain ⟨k, hk, hk'⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
    by_cases hji : j = i
    · exact mem_insert.mpr (.inl hji)
    apply mem_insert.mpr
    right
    rcases mem_insert.mp hk with (rfl | hk)
    · have hi := (mem_insert.mp hk').resolve_left (Ne.symm hji)
      exact mem_biUnion.mpr ⟨j, hsym j _ hi, mem_insert_self _ _⟩
    · refine mem_biUnion.mpr ⟨k, hk, ?_⟩
      rcases mem_insert.mp hk' with (rfl | hk')
      · exact mem_insert_self _ _
      · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hji, hsym j k hk'⟩))
  have hb := card_biUnion_le_card_mul (N i) T D hT
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_insert_le _ _
    _ ≤ D * D + 1 := Nat.add_le_add_right (hb.trans (Nat.mul_le_mul_right D (hdeg i))) _
    _ = _ := by ring

private noncomputable def bit (i j : Fin n) (b : Bool) : ℝ :=
  if j ∈ scope N i then if b = decide (i = j) then 2 else 0 else 1

noncomputable def multiplier (i : Fin n) (ω : Fin n → Bool) : ℝ :=
  ∏ j, bit N i j (ω j)

theorem exclusive (hloop : ∀ i, i ∉ N i) (i j : Fin n) (hij : j ∈ N i)
    (ω : Fin n → Bool) : multiplier N i ω = 0 ∨ multiplier N j ω = 0 := by
  have hne : i ≠ j := by rintro rfl; exact hloop i hij
  cases h : ω j
  · right
    exact prod_eq_zero (mem_univ j) (by simp [bit, scope, h])
  · left
    exact prod_eq_zero (mem_univ j) (by simp [bit, scope, h, hij, hne])

private theorem bit_nonneg (i j : Fin n) (b : Bool) : 0 ≤ bit N i j b := by
  unfold bit
  split_ifs <;> norm_num

theorem multiplier_nonneg (i : Fin n) (ω : Fin n → Bool) : 0 ≤ multiplier N i ω :=
  prod_nonneg (fun j _ => bit_nonneg N i j (ω j))

theorem multiplier_le (hdeg : ∀ i, (N i).card ≤ D) (i : Fin n) (ω : Fin n → Bool) :
    multiplier N i ω ≤ (2 : ℝ) ^ (D+1) := by
  calc
    _ ≤ ∏ j, if j ∈ scope N i then (2 : ℝ) else 1 := by
      exact prod_le_prod (fun j _ => bit_nonneg N i j (ω j))
        (fun j _ => by unfold bit; split_ifs <;> norm_num)
    _ = (2 : ℝ) ^ (scope N i).card := by
      rw [prod_ite_mem univ (scope N i) (fun _ => (2 : ℝ))]
      simp
    _ ≤ _ := pow_le_pow_right₀ (by norm_num)
      ((card_insert_le _ _).trans (Nat.add_le_add_right (hdeg i) 1))

private theorem mean_product (f : Fin n → Bool → ℝ) (hf : ∀ j, ∑ b, f j b = 2) :
    (𝔼 ω : Fin n → Bool, ∏ j, f j (ω j)) = 1 := by
  rw [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum f]
  simp only [hf, prod_const, card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat]
  exact div_self (by positivity)

private theorem bit_sum (i j : Fin n) : ∑ b, bit N i j b = 2 := by
  by_cases h : j ∈ scope N i <;> by_cases he : i = j <;>
    norm_num [Fintype.sum_bool, bit, h, he]

theorem unbiased (i : Fin n) : (𝔼 ω, multiplier N i ω) = 1 :=
  mean_product (bit N i) (bit_sum N i)

/-- Outside the dependency neighborhood the second mixed moment factors. -/
theorem disjoint_moment (i j : Fin n) (hj : j ∉ near N i) :
    (𝔼 ω, multiplier N i ω * multiplier N j ω) = 1 := by
  have hd : Disjoint (scope N i) (scope N j) := by simpa [near] using hj
  simp only [multiplier, ← prod_mul_distrib]
  apply mean_product (fun k b => bit N i k b * bit N j k b)
  intro k
  by_cases hi : k ∈ scope N i
  · have hj' := disjoint_left.mp hd hi
    have hz (b) : bit N j k b = 1 := by simp [bit, hj']
    simp only [hz, mul_one]
    exact bit_sum N i k
  · have hz (b) : bit N i k b = 1 := by simp [bit, hi]
    simp only [hz, one_mul]
    exact bit_sum N j k

theorem moment_le (hdeg : ∀ i, (N i).card ≤ D) (i j : Fin n) :
    (𝔼 ω, multiplier N i ω * multiplier N j ω) ≤ (2 : ℝ) ^ (D + 1) := by
  calc
    _ ≤ 𝔼 ω, multiplier N i ω * (2 : ℝ) ^ (D + 1) :=
      expect_le_expect fun ω _ => mul_le_mul_of_nonneg_left
        (multiplier_le N hdeg j ω) (multiplier_nonneg N i ω)
    _ = _ := by rw [← expect_mul, unbiased, one_mul]

theorem covariance_le (hdeg : ∀ i, (N i).card ≤ D) (i j : Fin n) :
    |(𝔼 ω, multiplier N i ω * multiplier N j ω) - 1| ≤ (2 : ℝ) ^ (D + 1) := by
  have h := moment_le N hdeg i j
  have hp : 0 ≤ 𝔼 ω, multiplier N i ω * multiplier N j ω :=
    expect_nonneg (fun ω _ => mul_nonneg (multiplier_nonneg N i ω) (multiplier_nonneg N j ω))
  have ho : (1 : ℝ) ≤ 2 ^ (D + 1) := one_le_pow₀ (by norm_num)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Beamforming.Thinning
