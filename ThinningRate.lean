import ThinningPlanar
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.EquivFin

/-!
# From finite grids to the planar upper estimate for all team sizes

An arbitrary finite index type is permitted at each resolution. Positive
resolutions need at most (5 M)² sites. The zero design covers n below 25.
-/
open Finset
namespace Beamforming.Thinning
open Height

variable {n D : ℕ} {δ χ A B : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A convenient version of the fixed-size construction for finite grids. -/
theorem finite_design {I : Type*} [Fintype I] [DecidableEq I]
    (hm : Fintype.card I ≤ n) (hδ : 0 < δ) (hχ : 0 < χ)
    (d : V) (g : ℝ × ℝ → V) (hg : ∀ p, ‖g p‖ = 1) (P : I → ℝ × ℝ) (a : I → ℂ)
    (hdeg : ∀ i, (univ.filter (fun j => i ≠ j ∧
      ((P i).1 - (P j).1)^2 + ((P i).2 - (P j).2)^2 < δ^2)).card ≤ D) :
    ∃ (Q : Fin n → ℝ × ℝ) (b : Fin n → ℂ),
      (∀ i j, i ≠ j → δ^2 ≤ sqDist Q i j) ∧
      error χ d (g ∘ Q) b ≤ ‖(∑ i, a i • g (P i)) - d‖ ^ 2 + factor D χ * ∑ i, ‖a i‖ ^ 2 := by
  let e := (Fintype.equivFin I).symm
  have h' (i) : (univ.filter (fun j => i ≠ j ∧ sqDist (P ∘ e) i j < δ ^ 2)).card ≤ D := by
    refine le_trans (card_le_card_of_injOn e ?_ e.injective.injOn) (hdeg (e i))
    intro j hj
    obtain ⟨hne, hd⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _, fun h => hne (e.injective h), hd⟩
  obtain ⟨Q,b,hQ,hb⟩ := planar_design hm hδ hχ d g hg (P ∘ e) (a ∘ e) h'
  have hf : field (g ∘ (P ∘ e)) (a ∘ e) = ∑ i, a i • g (P i) :=
    e.sum_comp (fun i => a i • g (P i))
  have he : (∑ i, ‖(a ∘ e) i‖ ^ 2) = ∑ i, ‖a i‖ ^ 2 :=
    e.sum_comp (fun i => ‖a i‖ ^ 2)
  rw [hf, he] at hb
  exact ⟨Q,b,hQ,hb⟩

private theorem resolution (hn : 25 ≤ n) :
    ∃ M : ℕ, 1 ≤ M ∧ (5*M)^2 ≤ n ∧ Real.sqrt n ≤ 10 * (M : ℝ) := by
  have hp : 5 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hn
  let M := Nat.sqrt n / 5
  have hdown : 5*M ≤ Nat.sqrt n := by dsimp [M]; omega
  have hup : Nat.sqrt n < 10*M := by dsimp [M]; omega
  refine ⟨M, by dsimp [M]; omega, Nat.le_sqrt'.mp hdown, ?_⟩
  apply (Real.sqrt_le_iff).2
  exact ⟨by positivity, by exact_mod_cast (Nat.sqrt_lt'.mp hup).le⟩

/-- Resolution-independent degree, residual and energy estimates suffice
for the planar upper bound in the fixed-height theorem. -/
theorem planar_rate (hδ : 0 < δ) (hχ : 0 < χ) (d : V)
    (g : ℝ × ℝ → V) (hg : ∀ p, ‖g p‖ = 1)
    (ι : ℕ → Type*) [∀ M, Fintype (ι M)] [∀ M, DecidableEq (ι M)]
    (P : ∀ M, ι M → ℝ × ℝ) (a : ∀ M, ι M → ℂ)
    (hcard : ∀ M, 1 ≤ M → Fintype.card (ι M) ≤ (5*M)^2)
    (hdeg : ∀ M, 1 ≤ M → ∀ i, (univ.filter (fun j => i ≠ j ∧
      ((P M i).1 - (P M j).1)^2 + ((P M i).2 - (P M j).2)^2 < δ^2)).card ≤ D)
    (hres : ∀ M, 1 ≤ M → ‖(∑ i, a M i • g (P M i)) - d‖^2 ≤ A / (M:ℝ))
    (hen : ∀ M, 1 ≤ M → ∑ i, ‖a M i‖^2 ≤ B / (M:ℝ)) :
    ∃ U : ℝ, 0 < U ∧ ∀ n ≥ 1,
      ∃ (Q : Fin n → ℝ × ℝ) (b : Fin n → ℂ),
        (∀ i j, i ≠ j → δ^2 ≤ sqDist Q i j) ∧ error χ d (g ∘ Q) b ≤ U / Real.sqrt n := by
  let C := |A| + factor D χ * |B| + (‖d‖^2 + 1)
  have hf := factor_pos hχ D
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C * 10, by positivity, ?_⟩
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  by_cases hn25 : 25 ≤ n
  · obtain ⟨M,hM,hm,hr⟩ := resolution hn25
    have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
    obtain ⟨Q,b,hQ,hb⟩ := finite_design ((hcard M hM).trans hm) hδ hχ d g hg
      (P M) (a M) (hdeg M hM)
    refine ⟨Q,b,hQ,hb.trans ?_⟩
    have hc' : A + factor D χ * B ≤ C := by
      unfold C
      exact (add_le_add (le_abs_self A)
        (mul_le_mul_of_nonneg_left (le_abs_self B) hf.le)).trans
        (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ A / (M:ℝ) + factor D χ * (B / (M:ℝ)) :=
        add_le_add (hres M hM) (mul_le_mul_of_nonneg_left (hen M hM) hf.le)
      _ = (A + factor D χ * B) / (M:ℝ) := by ring
      _ ≤ C / (M:ℝ) := div_le_div_of_nonneg_right hc' hM'.le
      _ ≤ C * 10 / Real.sqrt n := by
        rw [div_le_div_iff₀ hM' hs, mul_assoc]
        exact mul_le_mul_of_nonneg_left hr hc.le
  · obtain ⟨Q,b,hQ,hb⟩ := pad (Nat.zero_le n) hδ χ d g (fun _ => 0) (fun _ => 0) (by simp)
    have hsmall : Real.sqrt n ≤ 10 := by
      apply (Real.sqrt_le_iff).2
      have hn'' : (n:ℝ) < 25 := by exact_mod_cast (lt_of_not_ge hn25)
      exact ⟨by norm_num, by linarith⟩
    refine ⟨Q,b,hQ,hb.trans_le ?_⟩
    have hd : ‖d‖^2 ≤ C := by
      unfold C
      linarith only [abs_nonneg A, mul_nonneg hf.le (abs_nonneg B)]
    simp [error, field]
    exact (le_div_iff₀ hs).mpr (mul_le_mul hd hsmall hs.le hc.le)

end Beamforming.Thinning
