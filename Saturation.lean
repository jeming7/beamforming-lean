import Packing
import SharpInterval

/-! Necessity of a saturated limiting density from convergence of the scaled
fixed-layout error. The analytic inputs are for test powers along a further
subsequence. We do not assume that a limiting density is optimal. -/
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open Beamforming.Rigidity Beamforming.Asymptotic
namespace Beamforming.Packing
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {m : ℕ} {δ ν χ k : ℝ} {d : V} {g : Vec m → V}
    {X : (n : ℕ) → Fin (n+1) → Vec m}

/-- The scaled fixed-layout infimum, with n+1 agents. -/
def layoutError (X : (n : ℕ) → Fin (n+1) → Vec m) (d : V) (g : Vec m → V)
    (k δ χ : ℝ) (n : ℕ) : ℝ :=
  scale k δ χ m (n+1) * sInf (Set.range (error χ d (g ∘ X n)))

def collected (X : (n : ℕ) → Fin (n+1) → Vec m) (g : Vec m → V)
    (k δ χ : ℝ) (z : V) (n : ℕ) : ℝ :=
  χ * (∑ i, power z (g (X n i))) / scale k δ χ m (n+1)

theorem fixed_layout_dual (hk : 0 < k) (hd : 0 < δ) (hc : 0 < χ)
    (z : V) (hz : z ≠ 0) (n : ℕ) :
    ‖⟪z,d⟫_ℂ‖^2 ≤ layoutError X d g k δ χ n *
      (‖z‖^2 * (scale k δ χ m (n+1))⁻¹ + collected X g k δ χ z n) := by
  have hp : 0 < scale k δ χ m (n+1) := scale_pos hk hd hc (Nat.succ_pos _)
  have hb : ‖⟪z,d⟫_ℂ‖^2 / (‖z‖^2 + χ * ∑ i, power z (g (X n i))) ≤
      sInf (Set.range (error χ d (g ∘ X n))) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨a,rfl⟩
    exact dual_bound hc d z hz (g ∘ X n) a le_rfl
  have hpos : 0 < ‖z‖^2 + χ * ∑ i, power z (g (X n i)) := by
    have := norm_pos_iff.mpr hz
    unfold power
    positivity
  apply ((div_le_iff₀ hpos).mp hb).trans_eq
  unfold layoutError collected
  field_simp

/-- A fixed-test upper estimate for collected power along s gives the
limiting dual inequality, with no optimizer or attainment assumption. -/
theorem limit_dual (hm : 0 < m) (hk : 0 < k) (hd : 0 < δ) (hc : 0 < χ)
    {s : ℕ → ℕ} (hs : StrictMono s)
    {L : ℝ} (hL : 0 < L) (hlim : Tendsto (layoutError X d g k δ χ) atTop (𝓝 L))
    {z : V} (hz : z ≠ 0) {B : ℝ}
    (hB : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, collected X g k δ χ z (s n) ≤ B + ε) :
    ‖⟪z,d⟫_ℂ‖^2 ≤ L * B := by
  have hseq := hs.tendsto_atTop
  have he := hlim.comp hseq
  have hinv := (inv_scale_limit (show 0 < (m : ℝ) by exact_mod_cast hm) hk hd hc).comp
    ((tendsto_add_atTop_nat 1).comp hseq)
  have hzero : Tendsto (fun n => ‖z‖^2 * (scale k δ χ m (s n + 1))⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (‖z‖^2)
  have hright : Tendsto (fun ε : ℝ => L * (B + ε)) (𝓝[>] 0) (𝓝 (L * B)) := by
    have t : ContinuousAt (fun ε : ℝ => L * (B + ε)) 0 := by fun_prop
    simpa using t.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  apply ge_of_tendsto hright
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have ht := he.mul (hzero.add_const (B + ε))
  rw [zero_add] at ht
  apply ge_of_tendsto ht
  filter_upwards [hB ε hε, he.eventually (lt_mem_nhds hL)] with n hn hn'
  exact (fixed_layout_dual hk hd hc z hz (s n)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hn) hn'.le)

/-- A sequence of fixed tests approximates the selected angular dual test
in pairing and in the power majorant associated to the limiting density.
The prefactor in the spatial integral is absorbed into W. -/
def ApproxOn (X : (n : ℕ) → Fin (n+1) → Vec m) (d : V) (g : Vec m → V)
    (k δ χ : ℝ) (s : ℕ → ℕ) (P Q : ℝ) : Prop :=
  ∃ (w : ℕ → V) (B : ℕ → ℝ),
    Tendsto (fun j => ‖⟪w j,d⟫_ℂ‖^2) atTop (𝓝 P) ∧ Tendsto B atTop (𝓝 Q) ∧
    ∀ j, w j ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, collected X g k δ χ (w j) (s n) ≤ B j + ε

/-- Optimality forces the weak limit. The normalization P is the squared
pairing of the distinguished test. No inequality between the power of a
limiting density and the filled density is taken as an input. -/
theorem shape_of_optimal (hm : 0 < m) (hk : 0 < k) (hd : 0 < δ) (hc : 0 < χ)
    (pack : PeriodicBound m δ ν) (sep : ∀ n, Spaced δ (X n))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hscale : ∀ n, (r n)^m = ((n+1 : ℕ) : ℝ))
    {W : Vec m → ℝ} {τ : ℝ} (T : Threshold volume W ν τ)
    {L P : ℝ} (hL : 0 < L) (hlim : Tendsto (layoutError X d g k δ χ) atTop (𝓝 L))
    (hnorm : P = L * ∫ x, W x * filled W ν τ x)
    (limits : ∀ s : ℕ → ℕ, StrictMono s →
      ∃ (t : ℕ → ℕ) (f : Vec m → ℝ), StrictMono t ∧
        VagueAlong volume (sequence r X) (s ∘ t) f ∧ Integrable f volume ∧
        ApproxOn X d g k δ χ (s ∘ t) P (∫ x, W x * f x))
    (φ : Vec m → ℝ) (hcφ : Continuous φ) {C : ℝ} (h : ∀ x, |φ x| ≤ C) :
    Tendsto (fun n => empirical (sequence r X) n φ) atTop (𝓝 (∫ x, φ x * filled W ν τ x)) := by
  refine rigidity_of_limits pack hd sep hr hscale T ?_ φ hcφ h
  intro s hs
  obtain ⟨t,f,ht,hv,hf,w,B,hw,hB,hpow⟩ := limits s hs
  refine ⟨t,f,ht,hv,hf,?_⟩
  apply le_of_mul_le_mul_left _ hL
  rw [← hnorm]
  exact le_of_tendsto_of_tendsto' hw (hB.const_mul L) fun j =>
    limit_dual hm hk hd hc (hs.comp ht) hL hlim (hpow j).1 (hpow j).2

end
end Beamforming.Packing
