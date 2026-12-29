import Lift
import SlabPacking

/-! Fixed-height rate. The counting and summation steps are explicit. The
analytic inputs are separately identified in the statement below. -/
namespace Beamforming
noncomputable section
open scoped InnerProductSpace
open Height
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Remove the most distant remaining agent. Its contribution is bounded
by twice the difference of successive square roots. -/
theorem shell_sum (r w : Fin n → ℝ) {C K : ℝ} (hc : 0 < C) (hk : 0 < K)
    (hr : ∀ i, 0 ≤ r i) (hw : ∀ i, w i ≤ K / (1 + r i))
    (hn : ∀ t : ℝ, 0 ≤ t →
      ((Finset.univ.filter (fun i => r i ≤ t)).card : ℝ) ≤ C*(1+t)^2) :
    ∀ S : Finset (Fin n), ∑ i ∈ S, w i ≤ 2*K*Real.sqrt C * Real.sqrt (S.card : ℝ) := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    obtain ⟨i,hi,hmax⟩ := S.exists_max_image r hS
    have hp : 0 < 1 + r i := by linarith [hr i]
    have hsub : S ⊆ Finset.univ.filter (fun j => r j ≤ r i) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmax j hj⟩
    have hcount := (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hsub)).trans
      (hn (r i) (hr i))
    have hroot := Real.sqrt_le_sqrt hcount
    rw [Real.sqrt_mul hc.le,Real.sqrt_sq hp.le] at hroot
    let x := Real.sqrt (S.card : ℝ)
    let y := Real.sqrt ((S.erase i).card : ℝ)
    have hxy : y ≤ x := Real.sqrt_le_sqrt (Nat.cast_le.mpr
      (Finset.card_le_card (Finset.erase_subset _ _)))
    have hd : (x-y)*(x+y) = 1 := by
      have hz : ((S.erase i).card : ℝ) + 1 = (S.card : ℝ) := by
        exact_mod_cast Finset.card_erase_add_one hi
      dsimp [x,y]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) S.card),
        Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (S.erase i).card)]
    have hmul : 1 ≤ (x-y)*(2*Real.sqrt C*(1+r i)) := by
      conv_lhs => rw [← hd]
      change x ≤ Real.sqrt C * (1 + r i) at hroot
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hxy,hroot]) (sub_nonneg.mpr hxy)
    have hpiece : w i ≤ 2*K*Real.sqrt C*(x-y) := by
      refine (hw i).trans ((div_le_iff₀ hp).mpr ?_)
      nlinarith only [mul_le_mul_of_nonneg_left hmul hk.le]
    have hprev := ih (S.erase i) (Finset.erase_ssubset hi)
    rw [← Finset.sum_erase_add _ _ hi]
    change _ + w i ≤ 2*K*Real.sqrt C*x
    change _ ≤ 2*K*Real.sqrt C*y at hprev
    linarith only [hprev,hpiece]

def radius (p : Plane) := max |p.1| |p.2|

/-- Uniform over all feasible arrays and all unit vertical phases.
Only the pointwise decay estimate is used here. -/
theorem slab_power {δ H K : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H)
    (g : Plane → V) (z : V) (hK : 0 < K)
    (hdecay : ∀ p, power z (g p) ≤ K / (1 + radius p)) :
    ∃ L : ℝ, 0 < L ∧ ∀ {n : ℕ} (X : Slab n) (k α : ℝ), Realizes X.1 δ H X.2 →
      ∑ i, power z (lifted k α X.2 (g ∘ X.1) i) ≤ L * Real.sqrt n := by
  obtain ⟨C,hC,hcount⟩ := SlabPacking.count_bound hδ hH
  refine ⟨2*K*Real.sqrt C, by positivity, ?_⟩
  intro n X k α hx
  have hr (i : Fin n) : 0 ≤ radius (X.1 i) :=
    (abs_nonneg _).trans (le_max_left _ _)
  have hb := shell_sum (fun i => radius (X.1 i)) (fun i => power z (g (X.1 i))) hC hK
    hr (fun i => hdecay _) (hcount X.1 X.2 hx.2 hx.1) Finset.univ
  simp only [lift_power, Function.comp_apply]
  simpa only [Finset.card_univ, Fintype.card_fin] using hb

/-- Two-sided bounds with constants independent of n. The two analytic inputs
are a decaying test correlated with the target and planar approximants.
The latter may have arbitrarily non-optimal constants. -/
theorem fixed_height_bounds {δ H χ : ℝ} (hδ : 0 < δ) (hH : 0 ≤ H) (hc : 0 < χ)
    (k α : ℝ) (g : Plane → V) (d : V)
    (htest : ∃ (z : V) (K : ℝ), 0 < K ∧ 0 < ‖⟪z,d⟫_ℂ‖ ∧
      ∀ p, power z (g p) ≤ K / (1 + radius p))
    (hplanar : ∃ (U : ℝ) (N : ℕ), 0 < U ∧ ∀ n ≥ N,
      ∃ (P : Fin n → Plane) (a : Fin n → ℂ),
        (∀ i j, i ≠ j → δ^2 ≤ sqDist P i j) ∧
        error χ d (g ∘ P) a ≤ U / Real.sqrt n) :
    ∃ (c U : ℝ) (N : ℕ), 0 < c ∧ 0 < U ∧ ∀ n ≥ N,
      c / Real.sqrt n ≤ slabError n k α χ δ H Set.univ d g ∧
      slabError n k α χ δ H Set.univ d g ≤ U / Real.sqrt n := by
  obtain ⟨z,K,hK,hzd,hdecay⟩ := htest
  obtain ⟨L,hL,hpow⟩ := slab_power hδ hH g z hK hdecay
  obtain ⟨U,N,hU,hdesign⟩ := hplanar
  have hz : z ≠ 0 := by
    intro he
    simp [he] at hzd
  let D := ‖z‖^2 + χ*L
  have hD : 0 < D := by unfold D; positivity
  refine ⟨‖⟪z,d⟫_ℂ‖^2 / D, U, max N 1, by positivity, hU, ?_⟩
  intro n hn
  have hone : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1).trans hn
  have hr : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hone
  obtain ⟨P,a,hsep,herr⟩ := hdesign n ((le_max_left _ _).trans hn)
  let X : Slab n := (P,fun _ => 0)
  have hX : inSlab Set.univ δ H X := by
    refine ⟨fun _ => Set.mem_univ _, fun _ => ⟨le_rfl,hH⟩, ?_⟩
    intro i j hij
    simpa only [X,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] using hsep i j hij
  have hi := interval hc d z hz (inSlab (n := n) Set.univ δ H)
    (fun Y => lifted k α Y.2 (g ∘ Y.1)) (M := L*Real.sqrt n)
    (fun Y hY => hpow Y k α hY.2) X hX a
  constructor
  · refine le_trans ?_ hi.1
    rw [div_div]
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by have := norm_pos_iff.mpr hz; positivity)
    unfold D
    linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg ‖z‖)]
  · refine hi.2.trans ?_
    have h0 : lifted k α X.2 (g ∘ X.1) = g ∘ P := by
      funext i
      simp [lifted, phase, X]
    rw [h0]
    exact herr

end
end Beamforming
